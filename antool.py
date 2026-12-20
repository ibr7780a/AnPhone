#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
AnTool - FileVault for a rooted Android phone (Termux).

One file: a real backend (browse, edit, copy/move, delete, chmod/chown, zip,
search, upload/download, partitions, androidfs archives, photo/audio/APK tools, real app icons)
plus the FileVault web app embedded inside it.

    python AnTool.py                      start the server (prints URL + PIN)
    python AnTool.py --embed FILE.html    patch + embed a web app into this script
    python AnTool.py --dev FILE.html      serve FILE.html directly (patched in memory)
    python AnTool.py --selftest           run the built-in tests (no root needed)
Flags: --port N  --local  --debug
"""
import argparse
import base64
import collections
import errno
import hashlib
import io
import json
import math
import mimetypes
import os
import platform
import random
import re
import secrets
import shlex
import shutil
import signal
import socket
import stat
import struct
import subprocess
import sys
import tarfile
import tempfile
import threading
import time
import traceback
import zipfile
import zlib
from http.cookies import SimpleCookie
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, quote, urlparse

try:
    import pwd
    import grp
except ImportError:  # pragma: no cover - not on Android/Linux
    pwd = grp = None

# ===== 1. CONSTANTS, ERRORS, SMALL UTILS =====

VERSION = "2.1.0"
SESSION_TTL = 12 * 3600
MAX_JSON = 1024 * 1024
EDIT_LIMIT = 2 * 1024 * 1024
SE = "surrogateescape"
CHUNK = 256 * 1024
UPLOAD_CHUNK = 1024 * 1024
MAX_STREAMS = 32
MAX_RUNNING_JOBS = 3

PIN = ""
PORT = 0
LAN_IP = None
LOCAL_ONLY = False
DEBUG = False

QUIET = (BrokenPipeError, ConnectionResetError, ConnectionAbortedError, TimeoutError, socket.timeout)
q = shlex.quote


class ApiError(Exception):
    """User-facing failure. Engines raise it, the HTTP layer turns it into JSON."""

    def __init__(self, msg, status=400):
        Exception.__init__(self, msg)
        self.msg = msg
        self.status = status


def dbg(msg):
    if DEBUG:
        sys.stderr.write("[debug] %s\n" % msg)
        sys.stderr.flush()


def app_dir(*parts):
    p = os.path.join(os.path.expanduser("~"), ".antool", *parts)
    os.makedirs(p, exist_ok=True)
    return p


def trim_err(raw, limit=300):
    """Last useful line of a tool's output (bytes or str), for error messages."""
    if isinstance(raw, (bytes, bytearray)):
        raw = bytes(raw).decode("utf-8", SE)
    lines = [l.strip() for l in (raw or "").splitlines() if l.strip()]
    return (lines[-1] if lines else "unknown error")[:limit]


def clean_path(p):
    """Absolute, lexically normalised path. Rejects relative paths and NUL."""
    if not isinstance(p, str) or not p.startswith("/"):
        raise ApiError("Path must be absolute: %s" % (str(p)[:200],))
    if "\0" in p:
        raise ApiError("Invalid path (NUL byte)")
    parts = []
    for seg in p.split("/"):
        if seg in ("", "."):
            continue
        if seg == "..":
            if parts:
                parts.pop()
            continue
        parts.append(seg)
    return "/" + "/".join(parts)


def join_path(d, n):
    return ("" if d == "/" else d) + "/" + n


def parent_of(p):
    return p.rsplit("/", 1)[0] or "/"


def base_of(p):
    return p.rsplit("/", 1)[1] if p != "/" else "/"


def valid_name(n):
    if not isinstance(n, str) or not n:
        raise ApiError("Name cannot be empty")
    if n in (".", ".."):
        raise ApiError("Invalid name")
    if "/" in n or "\0" in n:
        raise ApiError("Name cannot contain '/' or NUL")
    if len(n.encode("utf-8", SE)) > 255:
        raise ApiError("Name is too long (255 bytes max)")
    return n


def split_name(n, is_dir):
    """Base/extension split used by the unique-name rule (Appendix A.3 u())."""
    if is_dir:
        return n, ""
    if n.startswith(".") and n.count(".") == 1:
        return n, ""
    i = n.rfind(".")
    if i > 0:
        return n[:i], n[i:]
    return n, ""


def unique_name(exists, name, is_dir=False):
    """'Name (1).ext' - identical to the shell helper u() so every layer agrees."""
    if not exists(name):
        return name
    b, e = split_name(name, is_dir)
    i = 1
    while True:
        t = "%s (%d)%s" % (b, i, e)
        if not exists(t):
            return t
        i += 1


def natural_key(s):
    return [(0, int(t), "") if t.isdigit() else (1, 0, t.lower()) for t in re.split(r"(\d+)", s) if t != ""]


def parse_range(header, size):
    """HTTP Range -> (start, end_inclusive) or None when absent. 416 when unsatisfiable."""
    if not header:
        return None
    m = re.match(r"^\s*bytes\s*=\s*(\d*)\s*-\s*(\d*)\s*$", header)
    if not m or (m.group(1) == "" and m.group(2) == "") or size <= 0:
        raise ApiError("Range not satisfiable", 416)
    a, b = m.group(1), m.group(2)
    if a == "":
        n = int(b)
        if n == 0:
            raise ApiError("Range not satisfiable", 416)
        return max(0, size - n), size - 1
    start = int(a)
    end = size - 1 if b == "" else min(int(b), size - 1)
    if start >= size or end < start:
        raise ApiError("Range not satisfiable", 416)
    return start, end


OCT_RE = re.compile(r"^[0-7]{3,4}$")
SYM_RE = re.compile(r"^([ugoa]*)([+\-=])([rwxXst]*)$")
OWNER_RE = re.compile(r"^[A-Za-z0-9_][A-Za-z0-9_.\-]*(:[A-Za-z0-9_][A-Za-z0-9_.\-]*)?$")


def valid_mode_spec(spec):
    s = (spec or "").strip()
    if OCT_RE.match(s):
        return s
    if s and all(SYM_RE.match(c.strip()) for c in s.split(",")):
        return s
    raise ApiError("Invalid mode '%s'. Use octal (755, 0644, 1777) or symbolic (u+rwX,go-w)." % s[:40])


def parse_mode_spec(spec, cur_mode=0, is_dir=False):
    """New permission bits from an octal or symbolic spec (chmod semantics)."""
    s = valid_mode_spec(spec)
    if OCT_RE.match(s):
        return int(s, 8) & 0o7777
    mode = cur_mode & 0o7777
    cls = {"u": (0o400, 0o200, 0o100, 0o4000), "g": (0o040, 0o020, 0o010, 0o2000), "o": (0o004, 0o002, 0o001, 0)}
    for clause in s.split(","):
        who, op, perms = SYM_RE.match(clause.strip()).groups()
        who = "ugo" if (not who or "a" in who) else who
        xok = is_dir or bool(mode & 0o111)
        add = 0
        clear = 0
        for c in who:
            r, w, x, sp = cls[c]
            clear |= r | w | x | sp
            for ch in perms:
                if ch == "r":
                    add |= r
                elif ch == "w":
                    add |= w
                elif ch == "x" or (ch == "X" and xok):
                    add |= x
                elif ch == "s":
                    add |= sp
                elif ch == "t" and c == "o":
                    add |= 0o1000
        if "t" in perms and "o" in who:
            clear |= 0o1000
        if op == "+":
            mode |= add
        elif op == "-":
            mode &= ~add
        else:
            mode = (mode & ~clear) | add
    return mode & 0o7777


def parse_owner(s):
    s = (s or "").strip()
    if not s:
        return ""
    if not OWNER_RE.match(s):
        raise ApiError("Invalid owner '%s'. Use user:group, uid:gid or user." % s[:40])
    return s


# ===== 2. ROOT SHELL LAYER (E1) =====

PRE = ("unset LD_PRELOAD LD_LIBRARY_PATH; "
       "export PATH=/system/bin:/system/xbin:/product/bin:/vendor/bin:/sbin:$PATH; ")
SU_CANDIDATES = ("/system/bin/su", "/system/xbin/su", "/sbin/su")
_su = {"path": None, "ok": False, "t": 0.0}
_su_lock = threading.Lock()
ROOT_SEM = threading.BoundedSemaphore(4)
_ns = {"nsenter": True}
CHILDREN = set()
CHILDREN_LOCK = threading.Lock()


def find_su():
    """Path of a working su (uid=0) or None. Failures are re-probed at most every 10 s."""
    with _su_lock:
        if _su["ok"]:
            return _su["path"]
        now = time.time()
        if now - _su["t"] < 10:
            return None
        _su["t"] = now
        cands = list(SU_CANDIDATES)
        w = shutil.which("su")
        if w and w not in cands:
            cands.append(w)
        for c in cands:
            if not os.path.exists(c):
                continue
            try:
                r = subprocess.run([c, "-c", "id"], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT, timeout=5)
            except (OSError, subprocess.SubprocessError):
                continue
            if b"uid=0" in r.stdout:
                _su.update(path=c, ok=True)
                return c
        return None


def have_root():
    return bool(find_su())


def need_root():
    su = find_su()
    if not su:
        raise ApiError("Root access is required for this action", 503)
    return su


def spawn(argv, stdin=False, stdout=subprocess.PIPE, stderr=subprocess.PIPE):
    """Child in its own process group so a timeout/cancel kills the whole tree."""
    p = subprocess.Popen(argv, stdin=subprocess.PIPE if stdin else subprocess.DEVNULL,
                         stdout=stdout, stderr=stderr, start_new_session=True)
    with CHILDREN_LOCK:
        CHILDREN.add(p)
    return p


def kill_proc(p):
    try:
        os.killpg(p.pid, signal.SIGKILL)
    except (OSError, ProcessLookupError):
        try:
            p.kill()
        except OSError:
            pass


def reap(p):
    with CHILDREN_LOCK:
        CHILDREN.discard(p)


def kill_all_children():
    with CHILDREN_LOCK:
        procs = list(CHILDREN)
    for p in procs:
        kill_proc(p)


def _su_argv(su, cmd, ns):
    inner = ("nsenter -t 1 -m -- sh -c " + q(cmd)) if (ns and _ns["nsenter"]) else cmd
    return [su, "-c", PRE + inner]


def rsh(cmd, timeout=60, ns=False, stdin=None, job=None):
    """Run a shell command as root -> (rc, stdout_bytes, stderr_bytes). One process per call."""
    su = need_root()
    for attempt in (0, 1):
        with ROOT_SEM:
            p = spawn(_su_argv(su, cmd, ns), stdin=stdin is not None)
            if job is not None:
                job.procs.append(p)
            try:
                out, err = p.communicate(stdin, timeout=timeout)
            except subprocess.TimeoutExpired:
                kill_proc(p)
                p.communicate()
                raise ApiError("Command timed out after %ds" % timeout, 504)
            finally:
                reap(p)
                if job is not None and p in job.procs:
                    job.procs.remove(p)
        if job is not None:
            job.check()
        if attempt == 0 and ns and _ns["nsenter"] and p.returncode in (126, 127) and b"nsenter" in err:
            _ns["nsenter"] = False  # device has no nsenter: fall back to the primary namespace
            continue
        return p.returncode, out, err
    return p.returncode, out, err


def rsh_text(cmd, **kw):
    rc, out, err = rsh(cmd, **kw)
    return rc, out.decode("utf-8", SE), err.decode("utf-8", SE)


def rsh_ok(cmd, what, **kw):
    """Run as root; raise a readable ApiError on failure; return stdout text."""
    rc, out, err = rsh_text(cmd, **kw)
    if rc != 0:
        raise ApiError("%s: %s" % (what, trim_err(err or out)))
    return out


class RootStream:
    """Streaming root command (cat/tar). Holds one su slot until closed."""

    def __init__(self, cmd, ns=False, job=None):
        su = need_root()
        if not ROOT_SEM.acquire(timeout=30):
            raise ApiError("Root is busy, try again", 503)
        try:
            self.p = spawn(_su_argv(su, cmd, ns), stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
        except Exception:
            ROOT_SEM.release()
            raise
        self.job = job
        if job is not None:
            job.procs.append(self.p)
        self.closed = False

    def read(self, n=CHUNK):
        return self.p.stdout.read1(n)

    def close(self):
        if self.closed:
            return
        self.closed = True
        try:
            if self.p.poll() is None:
                kill_proc(self.p)
            self.p.stdout.close()
            self.p.wait()
        finally:
            reap(self.p)
            if self.job is not None and self.p in self.job.procs:
                self.job.procs.remove(self.p)
            ROOT_SEM.release()

    def __enter__(self):
        return self

    def __exit__(self, *a):
        self.close()


# Shell helpers shared by the transfer/upload engines (Appendix A.3, ported exactly).
SH_FUNCS = r'''
u() {
  d="$1"; n="$2"; s="$3"; t="$d/$n"
  if [ ! -e "$t" ] && [ ! -L "$t" ]; then printf '%s\n' "$t"; return 0; fi
  if [ -d "$s" ]; then b="$n"; e=""; else
    case "$n" in
      .*.*) b="${n%.*}"; e=".${n##*.}";;
      .*)   b="$n"; e="";;
      *.*)  b="${n%.*}"; e=".${n##*.}";;
      *)    b="$n"; e="";;
    esac
  fi
  i=1
  while :; do
    t="$d/$b ($i)$e"
    if [ ! -e "$t" ] && [ ! -L "$t" ]; then printf '%s\n' "$t"; return 0; fi
    i=$((i+1))
  done
}
own() { o=$(stat -c %u:%g "$1" 2>/dev/null) && chown -hR "$o" "$2" 2>/dev/null; chcon --reference="$1" "$2" 2>/dev/null; return 0; }
'''


# ===== 3. PATH MODEL AND DRIVER CHOICE (E2) =====

PROTECTED_BASE = ["/", "/sdcard", "/storage", "/storage/emulated", "/storage/emulated/0", "/data", "/data/media",
                  "/data/media/0", "/system", "/vendor", "/product", "/odm", "/system_ext", "/proc", "/sys",
                  "/dev", "/mnt", "/cache"]
PROTECTED = set(PROTECTED_BASE) | {"/storage/self", "/storage/self/primary"}
for _p in PROTECTED_BASE:
    try:
        PROTECTED.add(os.path.realpath(_p))
    except OSError:
        pass
MEDIA_ROOTS = ("/sdcard", "/data/media", "/mnt/sdcard", "/mnt/runtime", "/mnt/user")


def canon(p):
    """Real path. Only for protected-path / mount / 'into itself' checks."""
    p = clean_path(p)
    try:
        if os.path.lexists(p) or not have_root():
            return os.path.realpath(p)
        rc, out, _ = rsh_text("readlink -f -- " + q(p), timeout=10)
        return clean_path(out.strip()) if rc == 0 and out.strip().startswith("/") else p
    except (OSError, ApiError):
        return p


def is_protected(p):
    p = clean_path(p)
    return p in PROTECTED or canon(p) in PROTECTED


def is_media_path(p):
    """FUSE/FAT media storage (internal /sdcard, other volumes under /storage)."""
    p = clean_path(p)
    if p.startswith("/storage/"):
        return True
    return any(p == r or p.startswith(r + "/") for r in MEDIA_ROOTS)


def nearest_existing(p):
    while p != "/" and not os.path.lexists(p):
        p = parent_of(p)
    return p


def py_can(path, write):
    """Can this Python process do the operation on path (or its nearest existing parent)?"""
    t = path if os.path.lexists(path) else nearest_existing(path)
    flags = os.W_OK if write else os.R_OK
    if os.path.isdir(t):
        flags |= os.X_OK
    return os.access(t, flags)


def pick(path, write=False):
    """'direct' when Python can do it, else 'root'. Archive paths are handled elsewhere."""
    if py_can(path, write):
        return "direct"
    if have_root():
        return "root"
    raise ApiError("Permission denied and root is not available", 503)


def escalate(path, write, direct_fn, root_fn):
    """Cheapest path first: direct I/O, then the same operation through su."""
    if pick(path, write) == "direct":
        try:
            return direct_fn()
        except OSError as e:
            if e.errno not in (errno.EACCES, errno.EPERM, errno.EROFS) or not have_root():
                raise
    return root_fn()


def oserr(e, what, path=""):
    """Map an OSError to a human ApiError."""
    if e.errno == errno.ENOENT:
        return ApiError("%s: not found: %s" % (what, path), 404)
    if e.errno in (errno.EACCES, errno.EPERM):
        return ApiError("Permission denied: %s" % path, 403)
    if e.errno == errno.EROFS:
        return ApiError("%s: read-only file system" % what, 409)
    if e.errno == errno.ENOSPC:
        return ApiError("%s: no space left on device" % what, 507)
    return ApiError("%s: %s" % (what, e.strerror or str(e)))


# ===== 4. REQUEST CONTEXT, LISTING, STAT, SEARCH (E3, E4) =====

class Cx:
    """What a mutating request knows: the user's settings and the notes to report back."""

    def __init__(self, auto=True, ovl=True, keep=True, job=None):
        self.auto = auto
        self.ovl = ovl
        self.keep = keep
        self.job = job
        self.notes = []

    def note(self, text):
        if text and text not in self.notes:
            self.notes.append(text)


_idnames = {"u": {}, "g": {}}


def uname(uid):
    c = _idnames["u"]
    if uid not in c:
        try:
            c[uid] = pwd.getpwuid(uid).pw_name if pwd else str(uid)
        except (KeyError, OSError):
            c[uid] = str(uid)
    return c[uid]


def gname(gid):
    c = _idnames["g"]
    if gid not in c:
        try:
            c[gid] = grp.getgrgid(gid).gr_name if grp else str(gid)
        except (KeyError, OSError):
            c[gid] = str(gid)
    return c[gid]


def chunk_quoted(paths, limit=60000):
    """Yield (paths, 'quoted quoted ...') groups that stay below the argv size limit."""
    cur, size = [], 0
    for p in paths:
        qp = q(p)
        if cur and size + len(qp) + 1 > limit:
            yield cur, " ".join(q(x) for x in cur)
            cur, size = [], 0
        cur.append(p)
        size += len(qp) + 1
    if cur:
        yield cur, " ".join(q(x) for x in cur)


class DirectFS:
    """Plain os.* access (what an unprivileged Termux process can do)."""

    @staticmethod
    def entry(path, name, st):
        isdir = stat.S_ISDIR(st.st_mode)
        link = None
        if stat.S_ISLNK(st.st_mode):
            try:
                link = os.readlink(path)
            except OSError:
                link = ""
            try:
                isdir = stat.S_ISDIR(os.stat(path).st_mode)  # follow once; loops raise ELOOP
            except OSError:
                isdir = False
        e = {"n": name, "d": 1 if isdir else 0, "b": st.st_size, "m": int(st.st_mtime),
             "mode": st.st_mode & 0o7777, "o": uname(st.st_uid), "g": gname(st.st_gid),
             "perm": stat.filemode(st.st_mode), "path": path}
        if link is not None:
            e["l"] = link
        return e

    @staticmethod
    def stat(path):
        try:
            st = os.lstat(path)
        except FileNotFoundError:
            return None
        return DirectFS.entry(path, base_of(path), st)

    @staticmethod
    def listdir(path):
        out = []
        with os.scandir(path) as it:
            for de in it:
                try:
                    st = de.stat(follow_symlinks=False)
                except OSError:
                    continue
                out.append(DirectFS.entry(join_path(path, de.name), de.name, st))
        return out


STAT_FMT = "%a|%A|%U|%G|%s|%Y|%F|%n"
ANCHOR = re.compile(r"^\d{1,4}\|[-dlbcps][-rwxsStT]{9}\|")


def parse_stat_records(text):
    """Split `stat -c STAT_FMT` output into records. A line that is not a record start belongs to
    the previous name (file names may contain newlines)."""
    if text.endswith("\n"):
        text = text[:-1]
    recs = []
    for line in text.split("\n"):
        if ANCHOR.match(line):
            recs.append(line)
        elif recs:
            recs[-1] += "\n" + line
    return recs


class RootFS:
    """Everything through `su -c`. One call per directory / batch, never one per file."""

    @staticmethod
    def entry(rec, path=None):
        f = rec.split("|", 7)
        if len(f) < 8:
            return None
        mode_s, perm, o, g, size, mtime, ftype, nm = f
        path = path or nm
        e = {"n": base_of(path), "d": 1 if ftype == "directory" else 0, "b": int(size or 0), "m": int(mtime or 0),
             "mode": int(mode_s, 8) & 0o7777, "o": o, "g": g, "perm": perm, "path": path}
        if perm[0] == "l":
            e["_link"] = 1
        return e

    @staticmethod
    def link_info(paths):
        """{symlink: (points_to_dir, target)} using two batched calls per chunk."""
        res = {}
        for plist, joined in chunk_quoted(paths):
            _, text, _ = rsh_text("stat -L -c '%%F|%%n' -- %s 2>/dev/null; true" % joined, timeout=20)
            want = set(plist)
            kinds = {}
            for line in text.split("\n"):
                kind, _, nm = line.partition("|")
                if nm in want:
                    kinds[nm] = kind == "directory"
            _, raw, _ = rsh("for f in %s; do printf '%%s\\0' \"$(readlink -- \"$f\")\"; done" % joined, timeout=20)
            targets = raw.decode("utf-8", SE).split("\0")
            for i, p in enumerate(plist):
                res[p] = (kinds.get(p, False), targets[i] if i < len(targets) else "")
        return res

    @staticmethod
    def finish_links(entries):
        links = [e for e in entries if e.pop("_link", 0)]
        if links:
            info = RootFS.link_info([e["path"] for e in links])
            for e in links:
                isdir, tgt = info.get(e["path"], (False, ""))
                e["d"] = 1 if isdir else 0
                e["l"] = tgt

    @staticmethod
    def stat_many(paths):
        out = {}
        for _, joined in chunk_quoted(paths):
            _, text, _ = rsh_text("stat -c %s -- %s 2>/dev/null; true" % (q(STAT_FMT), joined), timeout=20)
            for rec in parse_stat_records(text):
                e = RootFS.entry(rec)
                if e:
                    out[e["path"]] = e
        RootFS.finish_links(list(out.values()))
        return out

    @staticmethod
    def stat(path):
        return RootFS.stat_many([path]).get(path)

    @staticmethod
    def listdir(path):
        rc, text, err = rsh_text("find -H %s -mindepth 1 -maxdepth 1 -exec stat -c %s {} +" % (q(path), q(STAT_FMT)),
                                 timeout=20)
        recs = parse_stat_records(text)
        if not recs:
            low = (err or "").lower()
            if "no such file" in low:
                raise ApiError("Folder not found: %s" % path, 404)
            if rc != 0:
                raise ApiError("Cannot list %s: %s" % (path, trim_err(err)))
            if rsh("[ -d %s ]" % q(path), timeout=10)[0] != 0:
                raise ApiError("Not a folder: %s" % path)
            return []
        prefix = "/" if path == "/" else path + "/"
        out = []
        for rec in recs:
            nm = rec.split("|", 7)[7] if rec.count("|") >= 7 else ""
            e = RootFS.entry(rec, nm if nm.startswith(prefix) else prefix + base_of(nm))
            if e:
                out.append(e)
        RootFS.finish_links(out)
        return out

    @staticmethod
    def exists(path):
        return rsh("[ -e %s ] || [ -L %s ]" % (q(path), q(path)), timeout=10)[0] == 0

    @staticmethod
    def names(path):
        """All names inside a directory in one call (for unique-name decisions)."""
        _, raw, _ = rsh("find -H %s -mindepth 1 -maxdepth 1 -exec basename -a {} + 2>/dev/null; true" % q(path), timeout=20)
        return set(raw.decode("utf-8", SE).split("\n")) - {""}


def stat_entry(path):
    """Fresh entry for a path (direct first, then root) or None. Never cached (L3)."""
    try:
        e = DirectFS.stat(path)
    except PermissionError:
        e = None
        if not have_root():
            raise ApiError("Permission denied: %s" % path, 403)
    except OSError as ex:
        raise oserr(ex, "Stat failed", path)
    if e is None and not is_media_path(path) and have_root():
        e = RootFS.stat(path)
    return e


def path_exists(path):
    return stat_entry(path) is not None


def dir_names(d):
    """Set of names in a directory, direct or via root."""
    try:
        return set(os.listdir(d))
    except OSError:
        return RootFS.names(d)


def free_name(d, name, is_dir):
    names = dir_names(d)
    return unique_name(lambda n: n in names, name, is_dir)


def list_dir(path):
    def direct():
        try:
            return DirectFS.listdir(path)
        except FileNotFoundError:
            raise ApiError("Folder not found: %s" % path, 404)
        except NotADirectoryError:
            raise ApiError("Not a folder: %s" % path)

    storage = path == "/sdcard" or path.startswith(("/sdcard/", "/storage/"))
    try:
        return escalate(path, False, direct, lambda: RootFS.listdir(path))
    except PermissionError:
        raise ApiError("Permission denied: %s" % path, 403)
    except ApiError as e:
        if e.status == 503 and storage and os.path.isdir(path):  # exists but Termux may not read it: storage access not granted
            raise ApiError("Permission denied: %s. In Termux run: termux-setup-storage" % path, 403)
        raise
    except OSError as e:
        raise oserr(e, "Cannot list", path)


def api_list(path):
    path = clean_path(path or "/sdcard")
    arch = arch_of(path, True)
    if arch:
        return arch.list(path)
    items = list_dir(path)
    if any(it["n"] == "androidfs.bin" and not it["d"] for it in items) and archive_partitions(path):
        for it in items:
            if it["n"] == "androidfs.bin":
                it["afs"] = 1
    return {"ok": True, "path": path, "parent": parent_of(path), "items": items, "afs": ""}


# --- search (E4) ---

SEARCH_SKIP = ("/proc", "/sys", "/dev")
SEARCH_LIMIT = 150
SEARCH_SECONDS = 20


def glob_escape(s):
    return re.sub(r"([\\*?\[])", r"\\\1", s)


def walk_direct(base, cancel=None, deadline=None):
    """(dirpath, dirnames, filenames) like os.walk, skipping /proc /sys /dev, honouring cancel/deadline."""
    for dirpath, dirnames, filenames in os.walk(base, followlinks=False):
        if (cancel is not None and cancel.is_set()) or (deadline and time.time() > deadline):
            return
        dirnames[:] = [d for d in dirnames if join_path(dirpath, d) not in SEARCH_SKIP]
        yield dirpath, dirnames, filenames


def find_root(base, expr, limit, deadline, cancel=None, job=None, opts=""):
    """Paths from `find` run as root, streamed and stopped early (limit / deadline / cancel)."""
    cmd = "find -H %s %s \\( -path /proc -o -path /sys -o -path /dev \\) -prune -o %s -print" % (q(base), opts, expr)
    hits, buf = [], b""
    with RootStream(cmd, ns=False, job=job) as rs:
        while len(hits) <= limit and time.time() < deadline and not (cancel is not None and cancel.is_set()):
            chunk = rs.read(65536)
            if not chunk:
                break
            buf += chunk
            *lines, buf = buf.split(b"\n")
            hits.extend(l.decode("utf-8", SE) for l in lines if l)
        if buf and len(hits) <= limit:
            hits.append(buf.decode("utf-8", SE))
    return hits[:limit + 1]


def api_search(base, query, cancel):
    base = clean_path(base or "/sdcard")
    needle = (query or "").strip()
    if not needle:
        return {"ok": True, "items": [], "truncated": False}
    arch = arch_of(base, True)
    if arch:
        return arch.search(base, needle, cancel)
    deadline = time.time() + SEARCH_SECONDS
    nl = needle.lower()
    if pick(base) == "direct":
        paths = []
        for dirpath, dirnames, filenames in walk_direct(base, cancel, deadline):
            for n in dirnames + filenames:
                if nl in n.lower():
                    paths.append(join_path(dirpath, n))
            if len(paths) > SEARCH_LIMIT:
                break
        ents = [e for e in (DirectFS.stat(p) for p in paths[:SEARCH_LIMIT + 1]) if e]
    else:
        paths = find_root(base, "-iname %s" % q("*" + glob_escape(needle) + "*"), SEARCH_LIMIT, deadline, cancel)
        ents = list(RootFS.stat_many(paths).values())
        order = {p: i for i, p in enumerate(paths)}
        ents.sort(key=lambda e: order.get(e["path"], 0))
    trunc = len(ents) > SEARCH_LIMIT
    return {"ok": True, "items": ents[:SEARCH_LIMIT], "truncated": trunc}


# ===== 5. MOUNTS ENGINE (E9) =====

SHOW_MPS = ("/", "/system", "/vendor", "/product", "/odm", "/system_ext", "/data", "/cache", "/sdcard",
            "/storage/emulated")
OVERLAY_ROOT = "/data/adb/fv_overlay"
RW_CASCADE = (
    "mount -o rw,remount {mp} || mount -o remount,rw {mp}",
    "mount -t {fs} -o rw,remount {dev} {mp}",
    "toybox mount -o rw,remount {mp}",
    "busybox mount -o rw,remount {mp}",
    "blockdev --setrw {dev} && mount -o rw,remount {mp}",
)
RO_CASCADE = "mount -o ro,remount {mp} || mount -o remount,ro {mp} || toybox mount -o remount,ro {mp}"
_mcache = {"t": 0.0, "rows": []}


def unescape_mnt(s):
    return re.sub(r"\\([0-7]{3})", lambda m: chr(int(m.group(1), 8)), s)


def parse_mountinfo(text):
    rows = []
    for line in text.splitlines():
        if " - " not in line:
            continue
        left, right = line.split(" - ", 1)
        lf, rf = left.split(" "), right.split(" ")
        if len(lf) < 6 or len(rf) < 2:
            continue
        opts = lf[5].split(",")
        sopts = rf[2] if len(rf) > 2 else ""
        fs = rf[0]
        ro = "ro" in opts or ("ro" in sopts.split(",") and fs in ("erofs", "squashfs", "iso9660"))
        rows.append({"mp": unescape_mnt(lf[4]), "dev": rf[1], "fs": fs, "ro": ro, "opts": lf[5], "sopts": sopts})
    return rows


def read_mountinfo(fresh=False):
    """Mount table from the init namespace (root) or from our own namespace (no root)."""
    if not fresh and time.time() - _mcache["t"] < 2:
        return _mcache["rows"]
    text = ""
    if have_root():
        for ns in (True, False):  # init namespace first; else the namespace our su commands really run in
            try:
                rc, out, _ = rsh_text("cat /proc/self/mountinfo", ns=ns, timeout=15)
            except ApiError:
                continue
            if rc == 0 and out:
                text = out
                break
    if not text:
        try:
            with open("/proc/self/mountinfo", encoding="utf-8", errors=SE) as f:
                text = f.read()
        except OSError:
            text = ""
    _mcache.update(t=time.time(), rows=parse_mountinfo(text))
    return _mcache["rows"]


def mount_for(path):
    c = canon(path)
    best = None
    for r in read_mountinfo():
        mp = r["mp"]
        if mp == "/" or c == mp or c.startswith(mp.rstrip("/") + "/"):
            if best is None or len(mp) >= len(best["mp"]):
                best = r
    return best


def row_at(mp):
    hit = None
    for r in read_mountinfo(fresh=True):
        if r["mp"] == mp:
            hit = r
    return hit


def is_our_overlay(r):
    return bool(r) and r["fs"] == "overlay" and OVERLAY_ROOT in r["sopts"]


def mounts_view(archive_rows=()):
    rows = {}
    for r in read_mountinfo(fresh=True):
        if r["mp"] in SHOW_MPS or r["fs"] == "overlay":
            rows[r["mp"]] = {"mp": r["mp"], "dev": r["dev"], "fs": r["fs"], "ro": r["ro"], "ov": r["fs"] == "overlay"}
    out = sorted(rows.values(), key=lambda x: (x["mp"] != "/", x["mp"]))
    return out + list(archive_rows)


def overlay_name(mp):
    return re.sub(r"[^A-Za-z0-9_.-]", "_", mp.strip("/")) or "root"


def mount_overlay(row):
    mp = row["mp"]
    if mp == "/":
        raise ApiError("An overlay on / is not supported. Remount the specific partition (for example /system).", 409)
    base = "%s/%s" % (OVERLAY_ROOT, overlay_name(mp))
    cmd = ("mkdir -p %s/upper %s/work && mount -t overlay overlay -o "
           "lowerdir=%s,upperdir=%s/upper,workdir=%s/work,context=u:object_r:system_file:s0 %s"
           % (q(base), q(base), q(mp), q(base), q(base), q(mp)))
    rc, out, err = rsh_text(cmd, ns=True, timeout=30)
    r = row_at(mp)
    if rc != 0 or not is_our_overlay(r):
        raise ApiError("Overlay mount on %s failed: %s" % (mp, trim_err(err or out)), 409)
    _mcache["t"] = 0.0
    return "Mounted writable overlay on %s" % mp


def mount_rw(row, allow_overlay):
    """Make a mount writable: cascade in our namespace, then in init, then the overlay fallback."""
    mp = row["mp"]
    if is_our_overlay(row):
        return "%s already has a writable overlay" % mp
    if row["fs"] not in ("erofs", "squashfs", "iso9660"):
        for ns in (False, True):
            script = " || ".join("( %s )" % c.format(mp=q(mp), dev=q(row["dev"]), fs=q(row["fs"])) for c in RW_CASCADE)
            rsh_text(script, ns=ns, timeout=30)
            r = row_at(mp)
            if r and not r["ro"]:
                _mcache["t"] = 0.0
                return "Remounted %s read-write" % mp
    if allow_overlay:
        return mount_overlay(row)
    why = "%s (%s) cannot be remounted writable" % (mp, row["fs"])
    raise ApiError(why + ". Enable Overlay fallback in Settings to edit it." if row["fs"] in ("erofs", "squashfs")
                   else why + ": " + "all remount methods failed", 409)


def mount_ro(row):
    mp = row["mp"]
    if is_our_overlay(row):
        rc, out, err = rsh_text("umount %s || umount -l %s" % (q(mp), q(mp)), ns=True, timeout=30)
        r = row_at(mp)
        if rc != 0 and is_our_overlay(r):
            raise ApiError("Cannot remove the overlay on %s: %s" % (mp, trim_err(err or out)), 409)
        _mcache["t"] = 0.0
        return "Removed the overlay on %s" % mp
    for ns in (False, True):
        rsh_text(RO_CASCADE.format(mp=q(mp)), ns=ns, timeout=30)
        r = row_at(mp)
        if r and r["ro"]:
            _mcache["t"] = 0.0
            return "Set %s to read-only" % mp
    raise ApiError("Could not remount %s read-only" % mp, 409)


def api_remount(cx, mp, rw):
    mp = clean_path(mp)
    if arch_of(mp) or archive_mount_row(mp):
        return "androidfs overlay is already writable (backups active)"
    need_root()
    row = row_at(mp)
    if not row:
        raise ApiError("Mount point not found: %s" % mp, 404)
    return mount_rw(row, cx.ovl) if rw else mount_ro(row)


def ensure_writable(cx, path):
    """Auto-mount rule: before a change on a read-only mount, remount (or overlay) or refuse."""
    p = clean_path(path)
    if is_media_path(p) or arch_of(p) or py_can(p, True) or not have_root():
        return
    m = mount_for(p)
    if not m or not m["ro"]:
        return
    if cx.auto:
        cx.note(mount_rw(m, cx.ovl))
    elif cx.ovl:
        cx.note(mount_overlay(m))
    else:
        raise ApiError("%s is read-only. Enable Auto-mount or Overlay fallback in Settings." % m["mp"], 409)


# ===== 6. MUTATION, TRANSFER, DELETE, PERMISSIONS, ATOMIC SAVE (E5-E8, E10) =====

# --- E5 mutations: mkdir, touch, rename, duplicate ---

def new_mode(parent, is_dir):
    if is_media_path(parent):
        return 0o775 if is_dir else 0o664
    return 0o755 if is_dir else 0o644


def create_node(cx, parent, name, is_dir):
    parent, name = clean_path(parent), valid_name(name)
    path = join_path(parent, name)
    arch = arch_of(path)
    if arch:
        return arch.create(path, is_dir)
    ensure_writable(cx, parent)
    if path_exists(path):
        raise ApiError("Folder already exists" if is_dir else "File already exists", 409)
    mode = new_mode(parent, is_dir)

    def direct():
        if is_dir:
            os.mkdir(path, mode)
        else:
            os.close(os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, mode))
        try:
            os.chmod(path, mode)
        except OSError:
            pass

    def root():
        make = "mkdir -- %s" % q(path) if is_dir else ": > %s" % q(path)
        rsh_ok(SH_FUNCS + "%s && own %s %s && chmod %o %s" % (make, q(parent), q(path), mode, q(path)),
               "Cannot create folder" if is_dir else "Cannot create file")

    try:
        escalate(parent, True, direct, root)
    except OSError as e:
        raise oserr(e, "Cannot create folder" if is_dir else "Cannot create file", path)
    if stat_entry(path) is None:
        raise ApiError("%s was not created" % name)
    return {"ok": True, "path": path, "name": name}


def api_mkdir(cx, d, name):
    return create_node(cx, d, name, True)


def api_touch(cx, d, name):
    return create_node(cx, d, name, False)


def api_rename(cx, path, new_name):
    path, new_name = clean_path(path), valid_name(new_name)
    if is_protected(path):
        raise ApiError("Refusing to rename protected path %s" % path)
    parent = parent_of(path)
    dst = join_path(parent, new_name)
    arch = arch_of(path)
    if arch:
        return arch.rename(path, new_name)
    ensure_writable(cx, parent)
    if stat_entry(path) is None:
        raise ApiError("Item not found: %s" % path, 404)
    if path_exists(dst):
        raise ApiError("Name already exists", 409)

    def direct():
        os.rename(path, dst)

    def root():
        rsh_ok("mv -- %s %s" % (q(path), q(dst)), "Cannot rename")

    try:
        escalate(parent, True, direct, root)
    except OSError as e:
        raise oserr(e, "Cannot rename", path)
    if stat_entry(dst) is None:
        raise ApiError("Rename did not take effect")
    return {"ok": True, "path": dst, "name": new_name}


def api_duplicate(cx, path):
    path = clean_path(path)
    arch = arch_of(path)
    if arch and arch.is_partition_root(path):
        raise ApiError("Cannot duplicate a partition root.")
    ent = entry_any(path)
    if ent is None:
        raise ApiError("File not found: %s" % path, 404)
    parent, nm = parent_of(path), base_of(path)
    is_dir = bool(ent["d"])
    if not is_dir and "." in nm[1:]:
        i = nm.rfind(".")
        desired = nm[:i] + " copy" + nm[i:]
    else:
        desired = nm + " copy"
    res = transfer_one(cx, path, parent, move=False, name=desired)
    return {"ok": True, "path": res, "name": base_of(res)}



# --- E6 transfer engine: copy / move ---

MEDIA_FS = ("fuse", "sdcardfs", "vfat", "exfat", "msdos", "fuseblk")


def fs_class(path):
    """'media' = FUSE/FAT storage that cannot hold root metadata, 'root' = real Linux filesystems."""
    if is_media_path(path):
        return "media"
    m = mount_for(path)
    return "media" if m and (m["fs"].startswith("fuse") or m["fs"] in MEDIA_FS) else "root"


def tree_stats_direct(p):
    st = os.lstat(p)
    if not stat.S_ISDIR(st.st_mode):
        return 1, st.st_size
    n = b = 0
    for dp, _dns, fns in os.walk(p, followlinks=False):
        for f in fns:
            try:
                b += os.lstat(join_path(dp, f)).st_size
                n += 1
            except OSError:
                pass
    return n, b


def tree_stats_root(p):
    _, text, _ = rsh_text("find -H %s ! -type d -exec stat -c %%s {} + 2>/dev/null; true" % q(p), timeout=300)
    sizes = [int(x) for x in text.split() if x.isdigit()]
    return len(sizes), sum(sizes)


def tree_stats(p):
    arch = arch_of(p)
    if arch:
        return arch.stats(p)
    return tree_stats_direct(p) if pick(p) == "direct" else tree_stats_root(p)


def copy_meta(src_st, dst):
    for fn in (lambda: os.chmod(dst, src_st.st_mode & 0o7777), lambda: os.utime(dst, (src_st.st_atime, src_st.st_mtime))):
        try:
            fn()
        except OSError:
            pass


def copy_tree_direct(src, dst, job=None):
    st = os.lstat(src)
    if stat.S_ISLNK(st.st_mode):
        os.symlink(os.readlink(src), dst)
    elif stat.S_ISDIR(st.st_mode):
        os.mkdir(dst)
        for n in os.listdir(src):
            copy_tree_direct(join_path(src, n), join_path(dst, n), job)
        copy_meta(st, dst)
    elif stat.S_ISREG(st.st_mode):
        try:
            with open(src, "rb") as fi, open(dst, "wb") as fo:
                while True:
                    if job:
                        job.check()
                    b = fi.read(UPLOAD_CHUNK)
                    if not b:
                        break
                    fo.write(b)
                    if job:
                        job.add(len(b))
        except BaseException:
            try:
                os.remove(dst)
            except OSError:
                pass
            raise
        copy_meta(st, dst)


def remove_tree_direct(p):
    st = os.lstat(p)
    if stat.S_ISDIR(st.st_mode) and not stat.S_ISLNK(st.st_mode):
        shutil.rmtree(p)
    else:
        os.remove(p)


def verify_same(src, dst, what="copy"):
    """After a copy that precedes a delete: same file count and exact byte size, or undo the copy."""
    a, b = tree_stats(src), tree_stats(dst)
    if a != b:
        try:
            delete_path(Cx(), dst)
        except ApiError:
            pass
        raise ApiError("Verification failed after %s (%d files/%d bytes expected, %d/%d found). Source kept."
                       % (what, a[0], a[1], b[0], b[1]))


def root_snapshot(path):
    """{relative path: (mode, uid, gid, is_link)} for a whole tree in one call."""
    _, text, _ = rsh_text("find -H %s -exec stat -c '%%a|%%u|%%g|%%A|%%n' {} + 2>/dev/null; true" % q(path), timeout=300)
    snap, rx = {}, re.compile(r"^(\d{1,4})\|(\d+)\|(\d+)\|([-dlbcps][-rwxsStT]{9})\|(.*)$", re.S)
    recs = []
    for line in text.rstrip("\n").split("\n"):
        if re.match(r"^\d{1,4}\|\d+\|\d+\|[-dlbcps][-rwxsStT]{9}\|", line):
            recs.append(line)
        elif recs:
            recs[-1] += "\n" + line
    for rec in recs:
        m = rx.match(rec)
        if m:
            snap[m.group(5)[len(path):]] = (m.group(1), m.group(2), m.group(3), m.group(4)[0] == "l")
    return snap


def verify_repair_perms(src, dst):
    """A.4A: compare mode/owner of every item after cp -a and repair differences. -> repaired count."""
    a, b = root_snapshot(src), root_snapshot(dst)
    fixes = []
    for rel, (mode, uid, gid, link) in a.items():
        got = b.get(rel)
        if got is None or (got[0], got[1], got[2]) == (mode, uid, gid):
            continue
        t = q(dst + rel)
        fixes.append("chown -h %s:%s %s" % (uid, gid, t))
        if not link:
            fixes.append("chmod %s %s" % (mode, t))
    for i in range(0, len(fixes), 200):
        rsh("; ".join(fixes[i:i + 200]), timeout=120)
    return len(fixes) // 2


def root_poll_size(target, job, base, stop):
    """Real progress for a root copy: size of the growing destination, polled every 1.5 s."""
    while not stop.wait(1.5):
        try:
            _, out, _ = rsh_text("du -sk -- %s 2>/dev/null" % q(target), timeout=15)
            kb = int(out.split()[0]) if out.split() else 0
            job.set(done=base + kb * 1024)
        except (ApiError, ValueError):
            pass


def transfer_root(cx, src, dst_dir, move, name, ent):
    sc, dc = fs_class(src), fs_class(dst_dir)
    bridge = "media" in (sc, dc)
    is_dir = bool(ent["d"]) and "l" not in ent
    target = join_path(dst_dir, free_name(dst_dir, name, is_dir))
    guard = ("[ -d %s ] || { echo 'Destination is not a folder' >&2; exit 2; }; "
             "[ -e %s ] || [ -L %s ] || { echo 'Source not found' >&2; exit 3; }; "
             "[ ! -e %s ] && [ ! -L %s ] || { echo 'Name already exists' >&2; exit 4; }; "
             % (q(dst_dir), q(src), q(src), q(target), q(target)))
    if move and root_same_dev(src, dst_dir):
        rsh_ok(guard + "mv -f -- %s %s" % (q(src), q(target)), "Cannot move")
        cx.note("Moved with mv (same filesystem)")
        return target
    S, T = q(src), q(target)
    if bridge:
        copy = ("( cp -rfL %s %s ) 2>/dev/null || ( rm -rf %s; cp -rf %s %s ) 2>/dev/null || "
                "( rm -rf %s; if [ -d %s ]; then mkdir -p %s && ( cd %s && find . -type d ) | "
                "while read -r d; do mkdir -p %s/\"$d\"; done; ( cd %s && find . -type f ) | "
                "while read -r f; do cat %s/\"$f\" > %s/\"$f\"; done; else cat %s > %s; fi )"
                % (S, T, T, S, T, T, S, T, S, T, S, S, T, S, T))
    elif is_dir:
        copy = "mkdir %s && cp -a %s/. %s/" % (T, S, T)
    else:
        copy = "cp -a %s %s" % (S, T)
    stop = threading.Event()
    if cx.job:
        threading.Thread(target=root_poll_size, args=(target, cx.job, cx.job.done, stop), daemon=True).start()
    try:
        rc, out, err = rsh_text(guard + "{ %s; } || { rm -rf %s; exit 5; }" % (copy, T), timeout=3600, job=cx.job)
    except Cancelled:
        rsh("rm -rf -- %s" % T, timeout=120)  # never leave a half-written copy behind
        raise
    finally:
        stop.set()
    if rc != 0:
        raise ApiError("Cannot %s: %s" % ("move" if move else "copy", trim_err(err or out)))
    if bridge or not cx.keep:
        dmode, fmode = ("775", "664") if dc == "media" else ("755", "644")
        rsh_ok(SH_FUNCS + "own %s %s; find %s -type d -exec chmod %s {} +; find %s -type f -exec chmod %s {} +; "
               "restorecon -R %s 2>/dev/null || chcon -R --reference=%s %s 2>/dev/null; true"
               % (q(dst_dir), T, T, dmode, T, fmode, T, q(dst_dir), T), "Cannot set owner/permissions", timeout=300)
        cx.note("Owner and permissions re-stamped to match the destination")
    else:
        fixed = verify_repair_perms(src, target)
        cx.note("Permissions verified by stat" + (" (%d repaired)" % fixed if fixed else ""))
    if move:
        verify_same(src, target, "copy")
        delete_path(cx, src)
    return target


def root_same_dev(a, b):
    _, out, _ = rsh_text("stat -c %%d -- %s %s 2>/dev/null; true" % (q(a), q(b)), timeout=15)
    parts = out.split()
    return len(parts) == 2 and parts[0] == parts[1]


def transfer_direct(cx, src, dst_dir, move, name, ent):
    is_dir = bool(ent["d"]) and "l" not in ent
    final = join_path(dst_dir, free_name(dst_dir, name, is_dir))
    if move:
        try:
            if os.stat(src).st_dev == os.stat(dst_dir).st_dev:
                os.rename(src, final)  # same filesystem: atomic
                return final
        except OSError as e:
            if e.errno != errno.EXDEV:
                raise
    try:
        copy_tree_direct(src, final, cx.job)
    except BaseException:
        try:
            if os.path.lexists(final):
                remove_tree_direct(final)
        except OSError:
            pass
        raise
    if move:
        verify_same(src, final, "copy")
        remove_tree_direct(src)
    return final


def write_file_from_chunks(cx, dst, chunks, mode=None):
    """Write a byte stream to dst (direct, root or archive destination), atomically."""
    parent = parent_of(dst)
    arch = arch_of(dst)
    if arch:
        return arch.import_chunks(dst, chunks)
    if pick(parent, True) == "direct":
        tmp = join_path(parent, ".fv_cp_%s.part" % secrets.token_hex(4))
        try:
            with open(tmp, "wb") as f:
                for b in chunks:
                    f.write(b)
            os.replace(tmp, dst)
            if mode is not None:
                try:
                    os.chmod(dst, mode & 0o7777)
                except OSError:
                    pass
        except BaseException:
            try:
                os.remove(tmp)
            except OSError:
                pass
            raise
        return
    tmp = os.path.join(app_dir("tmp"), "cp_" + secrets.token_hex(6))
    try:
        with open(tmp, "wb") as f:
            for b in chunks:
                f.write(b)
        install_file(tmp, dst, parent, mode)
    finally:
        try:
            os.remove(tmp)
        except OSError:
            pass


def install_file(tmp, dst, ref_dir, mode=None):
    """Root-install a Termux temp file into a root-only folder with inherited owner/context."""
    m = mode if mode is not None else new_mode(ref_dir, False)
    rsh_ok(SH_FUNCS + "cp -f -- %s %s && own %s %s && chmod %o %s" % (q(tmp), q(dst), q(ref_dir), q(dst), m & 0o7777, q(dst)),
           "Cannot install file", timeout=600)


def copy_generic(cx, src, dst_dir, name, ent):
    """Cross-driver copy (androidfs <-> real filesystem) with plain read/write streams."""
    is_dir = bool(ent["d"]) and "l" not in ent
    final = join_path(dst_dir, free_name_any(dst_dir, name, is_dir))
    if is_dir:
        create_node(cx, dst_dir, base_of(final), True)
        for child in api_list(src)["items"]:
            copy_generic(cx, child["path"], final, child["n"], child)
    else:
        def gen():
            for b in file_chunks(src):
                if cx.job:
                    cx.job.check()
                    cx.job.add(len(b))
                yield b
        write_file_from_chunks(cx, final, gen(), ent.get("mode"))
    return final


def free_name_any(d, name, is_dir):
    arch = arch_of(d)
    if arch:
        names = {it["n"] for it in arch.list(d)["items"]}
        return unique_name(lambda n: n in names, name, is_dir)
    return free_name(d, name, is_dir)


def entry_any(path):
    arch = arch_of(path)
    return arch.stat(path) if arch else stat_entry(path)


def follow_entry(e):
    """For a symlink to a file: the target's size/times/mode (for reading and streaming)."""
    if e is None or "l" not in e or e["d"]:
        return e
    out = dict(e)
    out.pop("l")
    try:
        st = os.stat(e["path"])
        out.update(b=st.st_size, m=int(st.st_mtime), mode=st.st_mode & 0o7777, perm=stat.filemode(st.st_mode))
    except OSError:
        if have_root():
            _, text, _ = rsh_text("stat -L -c %%s -- %s 2>/dev/null; true" % q(e["path"]), timeout=15)
            if text.strip().isdigit():
                out["b"] = int(text.strip())
    return out


def perform_transfer(cx, src, dst_dir, move=False, name=None):
    src, dst_dir = clean_path(src), clean_path(dst_dir)
    if move and is_protected(src):
        raise ApiError("Refusing to move protected path %s" % src)
    ent = entry_any(src)
    if ent is None:
        raise ApiError("Source not found: %s" % src, 404)
    if entry_any(dst_dir) is None or not entry_any(dst_dir)["d"]:
        raise ApiError("Destination is not a folder: %s" % dst_dir, 404)
    cs, cd = canon(src), canon(dst_dir)
    if ent["d"] and (cd == cs or cd.startswith(cs.rstrip("/") + "/")):
        raise ApiError("Cannot move/copy folder into itself")
    if move and parent_of(src) == dst_dir and name is None:
        return src  # moving into the folder it is already in
    sa, da = arch_of(src), arch_of(dst_dir)
    if move and sa and sa.is_partition_root(src):
        raise ApiError("A partition root cannot be deleted or moved.")
    ensure_writable(cx, dst_dir)
    if move:
        ensure_writable(cx, parent_of(src))
    nm = name or base_of(src)
    if sa or da:
        final = copy_generic(cx, src, dst_dir, nm, ent)
        if move:
            verify_same(src, final, "copy")
            delete_path(cx, src)
        return final
    if pick(src) == "direct" and pick(dst_dir, True) == "direct":
        try:
            return transfer_direct(cx, src, dst_dir, move, nm, ent)
        except PermissionError:
            if not have_root():
                raise ApiError("Permission denied: %s" % src, 403)
    return transfer_root(cx, src, dst_dir, move, nm, ent)


def transfer_one(cx, src, dst_dir, move=False, name=None):
    """Copy or move one item and return its final path, read back from disk."""
    final = perform_transfer(cx, src, dst_dir, move, name)
    if final != clean_path(src) and entry_any(final) is None:
        raise ApiError("%s did not appear in %s after the %s" % (base_of(final), parent_of(final), "move" if move else "copy"))
    return final


def tree_bytes(p):
    try:
        return tree_stats(p)[1]
    except (ApiError, OSError):
        return 0


def transfer_many(cx, paths, dest, move):
    dest = clean_path(dest)
    ps = [clean_path(p) for p in paths]
    job, done, failed, cum = cx.job, 0, [], 0
    if job:
        job.set(msg="Preparing", total=sum(tree_bytes(p) for p in ps))
    for i, p in enumerate(ps):
        if job:
            job.check()
            job.set(msg="%s %s (%d/%d)" % ("Moving" if move else "Copying", base_of(p), i + 1, len(ps)))
        try:
            transfer_one(cx, p, dest, move)
            done += 1
        except Cancelled:
            raise
        except ApiError as e:
            failed.append({"path": p, "error": e.msg})
        except OSError as e:
            failed.append({"path": p, "error": oserr(e, "Transfer failed", p).msg})
        if job:
            cum += tree_bytes(p) if not move else 0
            job.set(done=max(job.done, cum))
    return {"ok": True, "done": done, "failed": failed, "notes": cx.notes}


# --- E7 delete engine ---

def secure_wipe_direct(path):
    st = os.lstat(path)
    if not stat.S_ISREG(st.st_mode) or st.st_size == 0:
        return
    with open(path, "r+b", buffering=0) as f:
        left = st.st_size
        while left > 0:
            n = min(left, 1048576)
            f.write(os.urandom(n))
            left -= n
        f.flush()
        os.fsync(f.fileno())


def secure_wipe_root(path):
    """A.5A: dd from /dev/urandom in 1 MiB, 4 KiB and 1-byte blocks, then sync."""
    script = ('find %s -type f | while IFS= read -r f; do s=$(stat -c %%s "$f"); a=$((s/1048576)); r=$((s%%1048576)); '
              'b=$((r/4096)); c=$((r%%4096)); '
              '[ $a -gt 0 ] && dd if=/dev/urandom of="$f" conv=notrunc bs=1048576 count=$a 2>/dev/null; '
              '[ $b -gt 0 ] && dd if=/dev/urandom of="$f" conv=notrunc bs=4096 seek=$((a*256)) count=$b 2>/dev/null; '
              '[ $c -gt 0 ] && dd if=/dev/urandom of="$f" conv=notrunc bs=1 seek=$((a*1048576+b*4096)) count=$c 2>/dev/null; '
              'done; sync; true' % q(path))
    rsh(script, timeout=3600)


def gone(path):
    try:
        os.lstat(path)
        return False
    except FileNotFoundError:
        return not (not is_media_path(path) and have_root() and RootFS.exists(path))
    except OSError:
        return not (have_root() and RootFS.exists(path))


def delete_path(cx, path, secure=False):
    path = clean_path(path)
    if is_protected(path):
        raise ApiError("Refusing to delete protected path %s" % path)
    arch = arch_of(path)
    if arch:
        return arch.delete(path)
    parent = parent_of(path)
    if stat_entry(path) is None:
        raise ApiError("Item not found: %s" % path, 404)
    ensure_writable(cx, parent)
    wipe = secure and not is_media_path(path)
    if pick(path, True) == "direct":
        try:
            if wipe:
                for dp, _dns, fns in os.walk(path):
                    for f in fns:
                        secure_wipe_direct(join_path(dp, f))
                if os.path.isfile(path):
                    secure_wipe_direct(path)
            remove_tree_direct(path)
            if gone(path):
                return "direct"
        except OSError:
            pass
    need_root()
    if wipe:
        secure_wipe_root(path)
    rungs = [("rm -rf", "rm -rf -- %s" % q(path), False),
             ("chattr + rm -rf", "chattr -R -i -a %s 2>/dev/null; rm -rf -- %s" % (q(path), q(path)), False),
             ("remount + rm -rf", "rm -rf -- %s" % q(path), True)]
    last = ""
    for label, cmd, remount in rungs:
        if remount:
            m = mount_for(parent)
            if not m or not m["ro"] or not (cx.auto or cx.ovl):
                continue
            cx.note(mount_rw(m, cx.ovl))
        rc, out, err = rsh_text(cmd, timeout=600, ns=remount)
        last = trim_err(err or out) if (rc != 0 or err) else last
        if gone(path):
            if label != "rm -rf":
                cx.note("Deleted with %s" % label)
            return label
    raise ApiError("Cannot delete %s: %s" % (base_of(path), last or "still present after all attempts"))


def api_delete(cx, paths, secure=False):
    done, failed = 0, []
    for p in paths:
        try:
            delete_path(cx, p, secure)
            done += 1
        except ApiError as e:
            failed.append({"path": p, "error": e.msg})
        except OSError as e:
            failed.append({"path": p, "error": oserr(e, "Cannot delete", p).msg})
    return {"ok": True, "done": done, "failed": failed, "notes": cx.notes}


# --- E8 permissions engine (chmod / chown) ---

def read_back(path):
    """(mode_octal_str, uid, gid, user, group) straight from the filesystem (through root when it is available)."""
    if have_root() and not is_media_path(path):
        rc, out, _ = rsh_text("stat -c '%%a %%u %%g %%U %%G' -- %s" % q(path), timeout=15)
        f = out.split()
        if rc == 0 and len(f) >= 5:
            return f[0], f[1], f[2], f[3], f[4]
    st = os.lstat(path)
    return "%o" % (st.st_mode & 0o7777), str(st.st_uid), str(st.st_gid), uname(st.st_uid), gname(st.st_gid)


def owner_matches(owner, got):
    if not owner:
        return True
    u, _, g = owner.partition(":")
    return ((not u or u in (got[1], got[3])) and (not g or g in (got[2], got[4])))


def bind_override(path, mode_spec, owner, recursive):
    """A.6C: stage a copy with the right attributes and bind-mount it over the real path."""
    tag = secrets.token_hex(4)
    stage = "/data/local/tmp/fv_bind/" + tag
    ent = stat_entry(path)
    isdir = bool(ent and ent["d"])
    target = stage if isdir else "%s/%s" % (stage, base_of(path))
    steps = ["mkdir -p %s" % q(stage),
             ("cp -a %s/. %s/" % (q(path), q(stage))) if isdir else ("cp -a %s %s" % (q(path), q(target)))]
    if mode_spec:
        steps.append("chmod %s%s %s" % ("-R " if recursive else "", q(mode_spec), q(target)))
    if owner:
        steps.append("chown -h%s %s %s" % ("R" if recursive else "", q(owner), q(target)))
    script = " && ".join(steps) + "; chcon --reference=%s %s 2>/dev/null; mount --bind %s %s" % (q(path), q(target), q(target), q(path))
    rsh_ok(script, "Bind-mount override failed", ns=True, timeout=120)


def apply_perm_root(path, mode_spec, owner, recursive):
    cmds = []
    if owner:
        cmds.append("chown -h%s %s %s" % ("R" if recursive else "", q(owner), q(path)))
    if mode_spec:
        cmds.append("chmod %s%s %s" % ("-R " if recursive else "", q(mode_spec), q(path)))
    rc, out, err = rsh_text(" && ".join(cmds), timeout=300)
    return rc, trim_err(err or out)


def apply_perm_direct(path, mode_spec, recursive):
    def one(p):
        st = os.lstat(p)
        if stat.S_ISLNK(st.st_mode):
            return
        os.chmod(p, (st.st_mode & ~0o7777) | parse_mode_spec(mode_spec, st.st_mode, stat.S_ISDIR(st.st_mode)))

    one(path)
    if recursive and os.path.isdir(path):
        for dp, dns, fns in os.walk(path):
            for n in dns + fns:
                one(join_path(dp, n))


def change_perm(cx, path, mode_spec, owner, recursive):
    """Apply, read back, escalate (remount RW -> init ns -> bind override) until it verifies."""
    ent = stat_entry(path)
    if ent is None:
        raise ApiError("Not found: %s" % path, 404)
    want_mode = parse_mode_spec(mode_spec, ent["mode"], bool(ent["d"])) if mode_spec else None
    note = "verified by stat"

    def verified():
        got = read_back(path)
        return (want_mode is None or int(got[0], 8) == want_mode) and owner_matches(owner, got)

    if not owner and pick(path, True) == "direct":
        try:
            apply_perm_direct(path, mode_spec, recursive)
            if verified():
                return note
        except OSError:
            pass
    need_root()
    rc, msg = apply_perm_root(path, mode_spec, owner, recursive)
    if rc == 0 and verified():
        return note
    m = mount_for(path)
    if m and m["ro"] and (cx.auto or cx.ovl):
        cx.note(mount_rw(m, cx.ovl))
        apply_perm_root(path, mode_spec, owner, recursive)
        if verified():
            return note + " after remount"
    rsh_text(" && ".join(c for c in ["chown -h%s %s %s" % ("R" if recursive else "", q(owner), q(path)) if owner else "",
                                    "chmod %s%s %s" % ("-R " if recursive else "", q(mode_spec), q(path)) if mode_spec else ""] if c),
             ns=True, timeout=300)
    if verified():
        return note + " in the init namespace"
    bind_override(path, mode_spec, owner, recursive)
    if verified():
        return "via bind-mount override"
    raise ApiError("Permission change did not stick on %s%s" % (path, (": " + msg) if msg else ""), 409)


def api_chmod(cx, path, mode, recursive, owner):
    path = clean_path(path)
    mode_spec = valid_mode_spec(mode) if (mode or "").strip() else ""
    owner = parse_owner(owner)
    if not mode_spec and not owner:
        raise ApiError("Nothing to change: give a mode or an owner")
    if recursive and is_protected(path):
        raise ApiError("Refusing recursive permission change on protected path %s" % path)
    arch = arch_of(path)
    if arch:
        return arch.chmod(path, mode_spec, owner, recursive)
    ensure_writable(cx, path)
    note = change_perm(cx, path, mode_spec, owner, bool(recursive))
    ent = stat_entry(path)
    return {"ok": True, "item": ent, "note": note, "notes": cx.notes}


def api_chmod_batch(cx, paths, file_mode, dir_mode, owner, recursive):
    fm = valid_mode_spec(file_mode) if (file_mode or "").strip() else ""
    dm = valid_mode_spec(dir_mode) if (dir_mode or "").strip() else ""
    owner = parse_owner(owner)
    if not fm and not dm and not owner:
        raise ApiError("Enter a files mode, a folders mode or an owner")
    done, failed = 0, []
    for p in paths:
        try:
            p = clean_path(p)
            arch = arch_of(p)
            ent = arch.stat(p) if arch else stat_entry(p)
            if ent is None:
                raise ApiError("Not found: %s" % p, 404)
            if recursive and ent["d"] and is_protected(p):
                raise ApiError("Refusing recursive permission change on protected path %s" % p)
            spec = dm if ent["d"] else fm
            if arch:
                arch.chmod(p, "", owner, False) if (owner and not spec) else arch.chmod(
                    p, spec, owner, bool(recursive and ent["d"]), fm if recursive else "", dm if recursive else "")
            else:
                ensure_writable(cx, p)
                if recursive and ent["d"]:
                    need_root()
                    if fm:
                        rsh_ok("find %s -type f -exec chmod %s {} +" % (q(p), q(fm)), "Cannot change file modes", timeout=600)
                    if dm:
                        rsh_ok("find %s -type d -exec chmod %s {} +" % (q(p), q(dm)), "Cannot change folder modes", timeout=600)
                    if owner:
                        rsh_ok("chown -hR %s %s" % (q(owner), q(p)), "Cannot change owner", timeout=600)
                    got = read_back(p)
                    if (dm and int(got[0], 8) != parse_mode_spec(dm, ent["mode"], True)) or not owner_matches(owner, got):
                        change_perm(cx, p, dm, owner, False)  # the top folder did not take it: escalate and verify
                elif spec or owner:
                    change_perm(cx, p, spec, owner, False)
            done += 1
        except ApiError as e:
            failed.append({"path": p, "error": e.msg})
    return {"ok": True, "done": done, "failed": failed, "notes": cx.notes}


# --- E10 read, atomic save, backups ---

def read_bytes(path, limit=None):
    def direct():
        with open(path, "rb") as f:
            return f.read() if limit is None else f.read(limit)

    def root():
        return rsh_ok_bytes("cat -- %s" % q(path) if limit is None else "head -c %d -- %s" % (limit, q(path)),
                            "Cannot read %s" % base_of(path))

    try:
        return escalate(path, False, direct, root)
    except FileNotFoundError:
        raise ApiError("File not found: %s" % path, 404)
    except IsADirectoryError:
        raise ApiError("%s is a folder" % path)
    except OSError as e:
        raise oserr(e, "Cannot read", path)


def rsh_ok_bytes(cmd, what, **kw):
    rc, out, err = rsh(cmd, timeout=kw.pop("timeout", 120), **kw)
    if rc != 0:
        raise ApiError("%s: %s" % (what, trim_err(err or out)))
    return out


def decode_text(raw):
    """-> (text, enc). BOM aware; strict UTF-8, else latin-1. Raises ApiError('Binary file')."""
    if raw[:3] == b"\xef\xbb\xbf":
        return raw[3:].decode("utf-8", "replace"), "utf-8-sig"
    if raw[:2] in (b"\xff\xfe", b"\xfe\xff"):
        enc = "utf-16-le" if raw[:2] == b"\xff\xfe" else "utf-16-be"
        try:
            return raw[2:].decode(enc), enc
        except UnicodeDecodeError:
            raise ApiError("Binary file", 415)
    if b"\0" in raw[:8192]:
        raise ApiError("Binary file", 415)
    try:
        return raw.decode("utf-8"), "utf-8"
    except UnicodeDecodeError:
        return raw.decode("latin-1"), "latin-1"


def encode_text(text, enc):
    enc = enc if enc in ("utf-8", "utf-8-sig", "utf-16-le", "utf-16-be", "latin-1") else "utf-8"
    try:
        if enc == "utf-8-sig":
            return b"\xef\xbb\xbf" + text.encode("utf-8")
        if enc == "utf-16-le":
            return b"\xff\xfe" + text.encode("utf-16-le")
        if enc == "utf-16-be":
            return b"\xfe\xff" + text.encode("utf-16-be")
        return text.encode(enc)
    except UnicodeEncodeError:
        raise ApiError("The text contains characters that the file's %s encoding cannot hold" % enc)


def api_read(path):
    path = clean_path(path)
    arch = arch_of(path)
    ent = follow_entry(arch.stat(path) if arch else stat_entry(path))
    if ent is None:
        raise ApiError("File not found: %s" % path, 404)
    if ent["d"]:
        raise ApiError("%s is a folder" % path)
    if ent["b"] > EDIT_LIMIT:
        raise ApiError("File too large to edit (limit 2 MB). Download it instead.", 413)
    raw = arch.read(path, EDIT_LIMIT + 1) if arch else read_bytes(path, EDIT_LIMIT + 1)
    text, enc = decode_text(raw)
    return {"ok": True, "content": text, "size": len(raw), "mtime": ent["m"], "enc": enc, "crlf": "\r\n" in text}


SAVE_SCRIPT = r'''
R=$(readlink -f -- {f}); MODE=$(stat -c %a -- "$R"); OWN=$(stat -c %u:%g -- "$R"); CTX=$(stat -c %C -- "$R" 2>/dev/null); DIR=$(dirname -- "$R")
ST={stage}; NEW="$DIR/.fv_new_$$"
if cp -f -- "$ST" "$NEW" && chown "$OWN" "$NEW" && chmod "$MODE" "$NEW" && {{ [ -z "$CTX" ] || chcon "$CTX" "$NEW" 2>/dev/null; true; }} && mv -f -- "$NEW" "$R" && cmp -s "$ST" "$R"; then echo HOW:atomic replace; exit 0; fi
rm -f "$NEW" 2>/dev/null
BK="$ST.bak"
if cp -f -- "$R" "$BK" && {{ chattr -i -- "$R" 2>/dev/null; true; }} && rm -f -- "$R" && cp -f -- "$ST" "$R" && chown "$OWN" "$R" && chmod "$MODE" "$R" && {{ [ -z "$CTX" ] || chcon "$CTX" "$R" 2>/dev/null; true; }}; then
  if cmp -s "$ST" "$R"; then rm -f "$BK"; echo HOW:backup and replace; exit 0; fi
  cp -f -- "$BK" "$R"; rm -f "$BK"
fi
cat -- "$ST" > "$R" && cmp -s "$ST" "$R" && {{ echo HOW:in-place write; exit 0; }}
echo "Could not write the file" >&2; exit 1
'''


def write_atomic(cx, path, data):
    """Replace a file's content keeping mode/owner/context. -> how (the method that worked)."""
    real = os.path.realpath(path) if os.path.lexists(path) else path
    if pick(real, True) == "direct":
        try:
            st = os.stat(real)
            tmp = join_path(parent_of(real), ".fv_new_%s" % secrets.token_hex(4))
            with open(tmp, "wb") as f:
                f.write(data)
            try:
                os.chmod(tmp, st.st_mode & 0o7777)
                os.chown(tmp, st.st_uid, st.st_gid)
            except OSError:
                pass
            os.replace(tmp, real)
            return "atomic replace"
        except OSError:
            try:
                os.remove(tmp)
            except (OSError, NameError):
                pass
    need_root()
    stage = os.path.join(app_dir("tmp"), "save_" + secrets.token_hex(6))
    try:
        with open(stage, "wb") as f:
            f.write(data)
        rc, out, err = rsh_text(SAVE_SCRIPT.format(f=q(path), stage=q(stage)), timeout=60)
    finally:
        try:
            os.remove(stage)
        except OSError:
            pass
    m = re.search(r"HOW:(.*)", out)
    if rc != 0 or not m:
        raise ApiError("Cannot save %s: %s" % (base_of(path), trim_err(err or out)))
    return m.group(1).strip() + " (root)"


def api_save(cx, path, content, enc):
    path = clean_path(path)
    data = encode_text(content if isinstance(content, str) else "", enc)
    if len(data) > 8 * EDIT_LIMIT:
        raise ApiError("Content too large to save from the editor", 413)
    arch = arch_of(path)
    if arch:
        size = arch.save(path, data)
        return {"ok": True, "size": size, "how": "androidfs overlay (previous block backed up)"}
    ent = stat_entry(path)
    if ent is None:
        raise ApiError("File not found: %s" % path, 404)
    if ent["d"]:
        raise ApiError("%s is a folder" % path)
    ensure_writable(cx, parent_of(os.path.realpath(path)) if os.path.lexists(path) else parent_of(path))
    how = write_atomic(cx, path, data)
    back = stat_entry(path)
    if back is None or back["b"] != len(data):
        raise ApiError("Saved, but the size on disk (%s) does not match" % (back["b"] if back else "missing"))
    return {"ok": True, "size": back["b"], "how": how, "notes": cx.notes}


_backup_run = {"id": None}


def backup_file(path, data=None):
    """Keep one copy of a file per run before it is changed (newest 10 runs are kept)."""
    dst = os.path.join(backup_run_dir(), "files", path.lstrip("/"))
    if os.path.exists(dst):
        return
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    with open(dst, "wb") as f:
        f.write(data if data is not None else read_bytes(path))


# ===== 7. ZIP, DOWNLOAD, UPLOAD, THUMBNAILS (E12) =====

MIME_EXTRA = {".apk": "application/vnd.android.package-archive", ".flac": "audio/flac", ".opus": "audio/ogg",
              ".m4a": "audio/mp4", ".mkv": "video/x-matroska", ".webm": "video/webm", ".heic": "image/heic",
              ".avif": "image/avif", ".md": "text/markdown; charset=utf-8", ".log": "text/plain; charset=utf-8",
              ".prop": "text/plain; charset=utf-8", ".smali": "text/plain; charset=utf-8"}


def guess_type(name):
    ext = os.path.splitext(name)[1].lower()
    return MIME_EXTRA.get(ext) or mimetypes.guess_type(name)[0] or "application/octet-stream"


def file_chunks(path, start=0, length=None, job=None, size=CHUNK):
    """Bytes of [start, start+length) of a file as chunks: direct open, androidfs, or `su -c cat`."""
    arch = arch_of(path)
    if arch:
        yield from arch.chunks(path, start, length, size)
        return
    f = None
    if pick(path) == "direct":
        try:
            f = open(path, "rb")
        except PermissionError:
            if not have_root():
                raise ApiError("Permission denied: %s" % path, 403)
    if f is not None:
        try:
            f.seek(start)
            left = length
            while left is None or left > 0:
                b = f.read(size if left is None else min(size, left))
                if not b:
                    break
                if left is not None:
                    left -= len(b)
                yield b
        finally:
            f.close()
        return
    if start == 0 and length is None:
        cmd = "cat -- %s" % q(path)
    elif length is None:
        cmd = "tail -c +%d -- %s" % (start + 1, q(path))
    else:
        cmd = ("dd if=%s iflag=skip_bytes,count_bytes skip=%d count=%d bs=262144 2>/dev/null || "
               "( tail -c +%d -- %s | head -c %d )" % (q(path), start, length, start + 1, q(path), length))
    with RootStream(cmd, job=job) as rs:
        while True:
            b = rs.read(size)
            if not b:
                break
            yield b


def tree_entries(path):
    """Every entry below (and including) path, parents before children."""
    arch = arch_of(path)
    if arch:
        return arch.tree(path)
    top = entry_any(path)
    if top is None:
        raise ApiError("Not found: %s" % path, 404)
    if pick(path) == "direct":
        out = [top]
        if top["d"] and "l" not in top:
            for dp, dns, fns in os.walk(path, followlinks=False):
                dns.sort()
                for n in sorted(dns) + sorted(fns):
                    e = DirectFS.stat(join_path(dp, n))
                    if e:
                        out.append(e)
        return out
    _, text, _ = rsh_text("find -H %s -exec stat -c %s {} + 2>/dev/null; true" % (q(path), q(STAT_FMT)), timeout=300)
    ents = [e for e in (RootFS.entry(r) for r in parse_stat_records(text)) if e]
    RootFS.finish_links(ents)
    ents.sort(key=lambda e: e["path"])
    return ents


def safe_arc(name):
    return name.encode("utf-8", "replace").decode("utf-8")


def zip_items(zf, paths, job=None, skip=None):
    """Write paths (files/folders) into an open ZipFile: structure, empty folders, unix modes."""
    ents = []
    for p in paths:
        base = parent_of(p)
        for e in tree_entries(p):
            ents.append((e, e["path"][len(base):].lstrip("/") if base != "/" else e["path"].lstrip("/")))
    if job:
        job.set(total=sum(e["b"] for e, _ in ents if not e["d"]), msg="Compressing")
    for e, arc in ents:
        if job:
            job.check()
        if skip and e["path"] == skip:
            continue
        mt = time.localtime(max(e["m"], 315532800))[:6]
        arc = safe_arc(arc)
        kind = e["perm"][0]
        if e["d"] and "l" not in e:
            zi = zipfile.ZipInfo(arc.rstrip("/") + "/", mt)
            zi.external_attr = ((stat.S_IFDIR | e["mode"]) << 16) | 0x10
            zf.writestr(zi, b"")
        elif "l" in e:
            zi = zipfile.ZipInfo(arc, mt)
            zi.external_attr = (stat.S_IFLNK | 0o777) << 16
            zf.writestr(zi, e["l"].encode("utf-8", SE))
        elif kind == "-":
            zi = zipfile.ZipInfo(arc, mt)
            zi.compress_type = zipfile.ZIP_DEFLATED
            zi.external_attr = (stat.S_IFREG | e["mode"]) << 16
            zi.file_size = e["b"]
            if job:
                job.set(msg="Compressing %s" % e["n"])
            try:
                with zf.open(zi, "w", force_zip64=e["b"] >= (1 << 31)) as out:
                    for b in file_chunks(e["path"], job=job):
                        out.write(b)
                        if job:
                            job.check()
                            job.add(len(b))
            except ApiError as ex:
                if job:
                    job.say("Skipped %s: %s" % (e["n"], ex.msg))


def api_zip(cx, paths, d):
    paths = [clean_path(p) for p in paths]
    if not paths:
        raise ApiError("Nothing to compress")
    d = clean_path(d or parent_of(paths[0]))
    ensure_writable(cx, d)
    name = free_name_any(d, (base_of(paths[0]) if len(paths) == 1 else "Archive") + ".zip", False)
    final = join_path(d, name)
    job = cx.job
    if arch_of(d):
        tmp = os.path.join(app_dir("tmp"), "zip_" + secrets.token_hex(6))
    elif pick(d, True) == "direct":
        tmp = join_path(d, ".fv_zip_%s.part" % secrets.token_hex(4))
    else:
        tmp = os.path.join(app_dir("tmp"), "zip_" + secrets.token_hex(6))
    try:
        with zipfile.ZipFile(tmp, "w", zipfile.ZIP_DEFLATED, allowZip64=True) as zf:
            zip_items(zf, paths, job, skip=final)
        if os.path.dirname(tmp) == d:
            os.replace(tmp, final)
        else:
            with open(tmp, "rb") as f:
                write_file_from_chunks(cx, final, iter(lambda: f.read(UPLOAD_CHUNK), b""), 0o664)
    finally:
        try:
            os.remove(tmp)
        except OSError:
            pass
    if entry_any(final) is None:
        raise ApiError("The archive was not created")
    return {"ok": True, "path": final, "name": name, "notes": cx.notes}


class SockStream:
    """Write-only, unseekable file object: ZipFile streams straight into the socket."""

    def __init__(self, wfile):
        self.w = wfile
        self.n = 0

    def write(self, b):
        self.w.write(b)
        self.n += len(b)
        return len(b)

    def tell(self):
        return self.n

    def flush(self):
        self.w.flush()


DL_TOKENS = {}
DL_LOCK = threading.Lock()


def tar_items(tf, paths):
    """Stream paths (files/folders) into an open streaming tarfile (mode='w|').
    Preserves directory structure, empty folders, symlinks, unix modes, and mtimes.
    Fast uncompressed streaming with zero full-archive RAM buffering."""
    for p in paths:
        base = parent_of(p)
        for e in tree_entries(p):
            arc = e["path"][len(base):].lstrip("/") if base != "/" else e["path"].lstrip("/")
            arc = safe_arc(arc)
            if not arc:
                continue
            kind = e["perm"][0]
            ti = tarfile.TarInfo(name=arc)
            ti.mtime = max(int(e.get("m") or 0), 0)
            try:
                ti.mode = int(e.get("mode") or (0o755 if e["d"] else 0o644))
            except Exception:
                ti.mode = 0o755 if e["d"] else 0o644
            if e["d"] and "l" not in e:
                ti.type = tarfile.DIRTYPE
                ti.size = 0
                tf.addfile(ti)
            elif "l" in e:
                ti.type = tarfile.SYMTYPE
                ti.linkname = e["l"]
                ti.size = 0
                tf.addfile(ti)
            elif kind == "-":
                ti.type = tarfile.REGTYPE
                ti.size = max(int(e.get("b") or 0), 0)
                if ti.size == 0:
                    tf.addfile(ti, io.BytesIO(b""))
                    continue
                try:
                    # Use a lightweight streaming reader so we don't buffer whole files in RAM
                    class _ChunkStream:
                        def __init__(self, path, max_len):
                            self._gen = file_chunks(path)
                            self._buf = b""
                            self._rem = max_len
                        def read(self, n=-1):
                            if self._rem <= 0:
                                return b""
                            if n is None or n < 0:
                                n = self._rem
                            n = min(n, self._rem)
                            while len(self._buf) < n:
                                try:
                                    nxt = next(self._gen)
                                except StopIteration:
                                    break
                                if not nxt:
                                    break
                                self._buf += nxt
                            if not self._buf:
                                # Pad zeros if file shrank during live streaming so tar stays valid
                                out = b"\x00" * n
                                self._rem -= len(out)
                                return out
                            out = self._buf[:n]
                            self._buf = self._buf[n:]
                            self._rem -= len(out)
                            return out
                    tf.addfile(ti, _ChunkStream(e["path"], ti.size))
                except (BrokenPipeError, ConnectionResetError, OSError):
                    raise
                except ApiError:
                    pass


def dl_prepare(sid, paths):
    paths = [clean_path(p) for p in paths]
    if not paths:
        raise ApiError("Nothing to download")
    for p in paths:
        if entry_any(p) is None:
            raise ApiError("Not found: %s" % p, 404)
    t = secrets.token_urlsafe(16)
    if len(paths) == 1:
        name = base_of(paths[0]) + ".tar"
    else:
        pdir = base_of(parent_of(paths[0]))
        name = (pdir + ".tar") if pdir and pdir != "/" else ("Files_%d_items.tar" % len(paths))
    with DL_LOCK:
        for k in [k for k, v in DL_TOKENS.items() if v["exp"] < time.time()]:
            del DL_TOKENS[k]
        DL_TOKENS[t] = {"paths": paths, "name": name, "sid": sid, "exp": time.time() + 120}
    return {"ok": True, "t": t, "name": name}


def dl_take(sid, t):
    with DL_LOCK:
        v = DL_TOKENS.pop(t, None)
    if not v or v["sid"] != sid or v["exp"] < time.time():
        raise ApiError("Download link expired", 410)
    return v


def upload_stream(cx, d, name, rfile, length):
    d, name = clean_path(d), valid_name(name)
    if length is None or length < 0:
        raise ApiError("Content-Length required", 411)
    ent = entry_any(d)
    if ent is None or not ent["d"]:
        raise ApiError("Upload folder not found: %s" % d, 404)
    ensure_writable(cx, d)
    final_name = free_name_any(d, name, False)
    final = join_path(d, final_name)
    arch = arch_of(d)
    direct = (not arch) and pick(d, True) == "direct"
    tmp = join_path(d, ".fv_up_%s.part" % secrets.token_hex(4)) if direct else os.path.join(app_dir("tmp"), "up_" + secrets.token_hex(6))
    got = 0
    try:
        with open(tmp, "wb") as f:
            while got < length:
                b = rfile.read(min(UPLOAD_CHUNK, length - got))
                if not b:
                    break
                f.write(b)
                got += len(b)
        if got != length:
            raise ApiError("Upload interrupted (%d of %d bytes received)" % (got, length))
        if direct:
            os.replace(tmp, final)
        else:
            with open(tmp, "rb") as f:
                write_file_from_chunks(cx, final, iter(lambda: f.read(UPLOAD_CHUNK), b""), 0o664)
    finally:
        try:
            os.remove(tmp)
        except OSError:
            pass
    back = entry_any(final)
    if back is None or back["b"] != length:
        raise ApiError("Upload finished but the file on disk does not match")
    return {"ok": True, "path": final, "name": final_name, "size": length, "notes": cx.notes}


_pil = {}


def get_pillow():
    if "m" not in _pil:
        try:
            from PIL import Image, ImageOps
            _pil["m"] = (Image, ImageOps)
        except ImportError:
            _pil["m"] = None
    return _pil["m"]


def thumb_bytes(path, w):
    """JPEG thumbnail bytes (cached) or None. Without Pillow: the original if small."""
    ent = follow_entry(entry_any(path))
    if ent is None or ent["d"]:
        raise ApiError("Not found", 404)
    w = max(32, min(512, int(w or 160) if str(w or "160").isdigit() else 160))
    key = hashlib.sha1(("%s|%s|%s|%s" % (path, ent["m"], ent["b"], w)).encode("utf-8", SE)).hexdigest()
    cache = os.path.join(app_dir("thumbs"), key + ".jpg")
    if os.path.isfile(cache):
        with open(cache, "rb") as f:
            return f.read(), "image/jpeg"
    pil = get_pillow()
    if pil is None:
        if ent["b"] <= EDIT_LIMIT:
            return b"".join(file_chunks(path)), guess_type(base_of(path))
        return None
    if ent["b"] > 64 * 1024 * 1024:
        return None
    Image, ImageOps = pil
    try:
        img = Image.open(io.BytesIO(b"".join(file_chunks(path))))
        img = ImageOps.exif_transpose(img)
        img.thumbnail((w, w))
        buf = io.BytesIO()
        img.convert("RGB").save(buf, "JPEG", quality=70)
    except Exception:  # noqa - unreadable/unsupported image: the UI falls back to the icon
        return None
    data = buf.getvalue()
    tmp = cache + ".tmp"
    with open(tmp, "wb") as f:
        f.write(data)
    os.replace(tmp, cache)
    return data, "image/jpeg"


def clear_thumbs():
    """Delete the cached thumbnails and app icons. -> number of files removed."""
    n = 0
    for sub in ("thumbs", "icons"):
        d = app_dir(sub)
        for f in os.listdir(d):
            try:
                os.remove(os.path.join(d, f))
                n += 1
            except OSError:
                pass
    _ic_pm["t"] = 0.0  # the installed-app list is read again as well
    return n


# ===== 8. JOBS (E13) =====

class Cancelled(Exception):
    """Raised inside a job when the user pressed Cancel."""


class Job:
    def __init__(self, kind, sid):
        self.id = secrets.token_urlsafe(9)
        self.kind, self.sid = kind, sid
        self.state, self.pct, self.msg = "queued", 0.0, "Queued"
        self.done = self.total = 0
        self.result = self.error = None
        self.log = collections.deque(maxlen=200)
        self.cancel = threading.Event()
        self.finished = threading.Event()
        self.procs = []
        self.t_end = 0.0
        self.lock = threading.Lock()

    def check(self):
        if self.cancel.is_set():
            raise Cancelled()

    def set(self, msg=None, pct=None, done=None, total=None):
        with self.lock:
            if msg is not None:
                self.msg = msg
            if done is not None:
                self.done = done
            if total is not None:
                self.total = total
            if pct is not None:
                self.pct = max(0.0, min(100.0, float(pct)))
            elif self.total > 0:
                self.pct = min(100.0, self.done * 100.0 / self.total)

    def add(self, n):
        self.set(done=self.done + n)

    def say(self, line):
        self.log.append(line)

    def kill(self):
        for p in list(self.procs):
            kill_proc(p)

    def public(self):
        return {"ok": True, "state": self.state, "pct": round(self.pct, 1), "msg": self.error or self.msg,
                "done": self.done, "total": self.total, "result": self.result, "log": list(self.log)[-60:]}


class Jobs:
    _d = {}
    _l = threading.Lock()
    _sem = threading.BoundedSemaphore(MAX_RUNNING_JOBS)

    @classmethod
    def start(cls, kind, sid, fn):
        j = Job(kind, sid)
        with cls._l:
            for k in [k for k, v in cls._d.items() if v.t_end and time.time() - v.t_end > 600]:
                del cls._d[k]
            cls._d[j.id] = j
        threading.Thread(target=cls._run, args=(j, fn), daemon=True).start()
        return j

    @classmethod
    def _run(cls, j, fn):
        while not cls._sem.acquire(timeout=0.3):  # global cap: the rest waits as 'queued'
            if j.cancel.is_set():
                break
        else:
            try:
                if not j.cancel.is_set():
                    j.state, j.msg = "running", "Running"
                    try:
                        j.result = fn(j)
                        j.state = "cancelled" if j.cancel.is_set() else "done"
                    except Cancelled:
                        j.state = "cancelled"
                    except ApiError as e:
                        j.state, j.error = "error", e.msg
                    except Exception as e:  # noqa - report, never crash the thread
                        j.state, j.error = "error", "Internal error: %s" % e
                        dbg(traceback.format_exc())
            finally:
                cls._sem.release()
        if j.state == "queued" or j.cancel.is_set() and j.state == "running":
            j.state = "cancelled"
        if j.state == "done":
            j.pct, j.msg = 100.0, "Done"
        elif j.state == "cancelled":
            j.msg = "Cancelled"
        j.t_end = time.time()
        j.finished.set()

    @classmethod
    def get(cls, jid, sid):
        with cls._l:
            j = cls._d.get(jid)
        if j is None or j.sid != sid:
            raise ApiError("Job not found", 404)
        return j


def run_job(kind, sid, fn, wait=1.5):
    """Run fn(job) as a job. Finished within `wait` seconds -> its result, else {ok, job}."""
    j = Jobs.start(kind, sid, fn)
    if j.finished.wait(wait):
        if j.state == "error":
            raise ApiError(j.error or "Failed")
        if j.state == "cancelled":
            raise ApiError("Cancelled")
        return j.result
    return {"ok": True, "job": j.id}


# ===== 9. BATCH ENGINE AND APK INFO (E11) =====

SCAN_KINDS = {
    "image": ("jpg", "jpeg", "png", "gif", "webp", "bmp", "heic", "avif", "tif", "tiff"),
    "audio": ("mp3", "wav", "ogg", "m4a", "aac", "flac", "opus", "amr", "mp4", "mkv", "webm", "mov", "avi", "3gp", "m4v"),
    "apk": ("apk", "apks", "apkm", "xapk", "xpk"),
}
BATCH_LIMIT = 2000
SCAN_LIMIT = {"apk": 500}


def walk_entries(base, want, mindepth=1, maxdepth=None, limit=BATCH_LIMIT, seconds=30, cancel=None):
    """Entries under base for which want(entry) is true, between depths. -> (entries, truncated).
    Direct: os.walk; root: one `find`, then one batched stat; androidfs: the archive tree."""
    base = clean_path(base)
    arch = arch_of(base, True)
    deadline = time.time() + seconds
    out = []
    if arch:
        depth0 = base.rstrip("/").count("/")
        for e in arch.tree(base):
            d = e["path"].count("/") - depth0
            if d >= mindepth and (maxdepth is None or d <= maxdepth) and want(e):
                out.append(e)
                if len(out) > limit:
                    break
    elif pick(base) == "direct":
        depth0 = 0 if base == "/" else base.count("/")
        for dp, dns, fns in walk_direct(base, cancel, deadline):
            d = (0 if dp == "/" else dp.count("/")) - depth0
            if maxdepth is not None and d + 1 >= maxdepth:
                dns[:] = []
            if d + 1 < mindepth:
                continue
            for n in dns + fns:
                e = DirectFS.stat(join_path(dp, n))
                if e and want(e):
                    out.append(e)
            if len(out) > limit:
                break
    else:
        opts = " ".join(["-mindepth %d" % mindepth] + (["-maxdepth %d" % maxdepth] if maxdepth is not None else []))
        paths = find_root(base, "", limit * 3, deadline, cancel, opts=opts)
        ents = RootFS.stat_many(paths)
        out = [ents[p] for p in paths if p in ents and want(ents[p])]
    trunc = len(out) > limit
    return out[:limit], trunc


def ext_of(name):
    return name.rsplit(".", 1)[1].lower() if "." in name.strip(".") else ""


def api_scan(root, kind, scope):
    if kind not in SCAN_KINDS:
        raise ApiError("Unknown scan kind")
    exts = SCAN_KINDS[kind]
    scope = int(scope) if str(scope).isdigit() else 2
    mind, maxd = (1, 1) if scope == 0 else (2, None) if scope == 1 else (1, None)
    if kind == "apk":
        maxd = 6 if maxd is None else maxd
    ents, trunc = walk_entries(root, lambda e: not e["d"] and ext_of(e["n"]) in exts, mind, maxd,
                               SCAN_LIMIT.get(kind, BATCH_LIMIT))
    return {"ok": True, "items": [{"path": e["path"], "n": e["n"], "b": e["b"], "m": e["m"], "d": 0} for e in ents],
            "truncated": trunc}


def api_batch_targets(base, scope, flt, ext):
    base = clean_path(base or "/sdcard")
    e = (ext or "").strip().lstrip(".").lower()
    if flt == "ext" and not e:
        raise ApiError("Enter an extension (e.g. apk or txt)")
    mind, maxd = {"folder": (1, 1), "sub": (2, None), "all": (1, None)}.get(scope, (1, 1))

    def want(x):
        if flt == "dirs":
            return bool(x["d"])
        if flt == "files":
            return not x["d"]
        if flt == "ext":
            return not x["d"] and x["n"].lower().endswith("." + e)
        return True

    ents, trunc = walk_entries(base, want, mind, maxd, BATCH_LIMIT)
    return {"ok": True, "truncated": trunc,
            "items": [{"path": x["path"], "n": x["n"], "d": bool(x["d"]), "b": x["b"], "m": x["m"]} for x in ents]}


def api_batch_content(cx, paths, mode, text, replace, pos, dry):
    if mode not in ("search", "add", "replace", "delete"):
        raise ApiError("Unknown operation")
    if not text:
        raise ApiError("Enter the target string")
    files, changed = [], 0
    for p in paths:
        p = clean_path(p)
        item = {"path": p, "count": 0, "changed": False}
        try:
            ent = entry_any(p)
            if ent is None or ent["d"]:
                continue
            if ent["b"] > EDIT_LIMIT:
                item["skipped"] = "Larger than 2 MB"
            else:
                arch = arch_of(p)
                raw = arch.read(p, EDIT_LIMIT + 1) if arch else read_bytes(p, EDIT_LIMIT + 1)
                content, enc = decode_text(raw)
                nl = "\r\n" if "\r\n" in content else "\n"
                new = content
                if mode == "search":
                    item["count"] = content.count(text)
                elif mode == "add":
                    line = text + nl
                    if pos == "prepend":
                        new = line + content
                    else:
                        new = content + ("" if (not content or content.endswith("\n")) else nl) + line
                    item["count"] = 1
                else:
                    item["count"] = content.count(text)
                    new = content.replace(text, "" if mode == "delete" else (replace or ""))
                item["changed"] = mode != "search" and new != content
                if item["changed"] and not dry:
                    if not arch:
                        backup_file(p, raw)
                    api_save(cx, p, new, enc)
        except ApiError as e:
            item["skipped"] = "Binary file" if e.status == 415 else e.msg
        changed += 1 if item["changed"] else 0
        files.append(item)
    return {"ok": True, "files": files, "changed": changed, "notes": cx.notes}


# --- tool capabilities: what is installed, and the install hints ---

HINTS = {
    "pillow": "Pillow is not installed. In Termux run: pkg install python-pillow",
    "ffmpeg": "ffmpeg is not installed. Run: pkg install ffmpeg",
    "tesseract": "tesseract is not installed. Run: pkg install tesseract (plus Arabic and English language data)",
    "aapt": "aapt is optional (pkg install aapt). APK names are read without it.",
}
_caps = {}


def which_any(*names):
    for n in names:
        p = shutil.which(n)
        if p:
            return p
    return None


def api_caps():
    if "v" not in _caps:
        ff = which_any("ffmpeg")
        encs = []
        if ff:
            try:
                out = subprocess.run([ff, "-hide_banner", "-encoders"], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                     stderr=subprocess.DEVNULL, timeout=30).stdout.decode("utf-8", SE)
                encs = sorted({m.group(1) for m in re.finditer(r"^\s[VAS][.A-Z]{5}\s+(\S+)", out, re.M)})
            except (OSError, subprocess.SubprocessError):
                pass
        _caps["v"] = {"pillow": get_pillow() is not None, "ffmpeg": bool(ff), "ffprobe": bool(which_any("ffprobe")),
                      "tesseract": bool(which_any("tesseract")), "aapt": bool(which_any("aapt2", "aapt")),
                      "encoders": encs, "hints": HINTS}
    su = find_su()
    return dict(_caps["v"], ok=True, root=bool(su), su=su or "")


def need_tool(name):
    c = api_caps()
    if not c[name]:
        raise ApiError(HINTS[name], 501)


def need_pillow():
    if get_pillow() is None:
        raise ApiError(HINTS["pillow"], 501)
    return get_pillow()


def need_encoder(enc):
    if enc not in api_caps()["encoders"]:
        raise ApiError("This ffmpeg build has no '%s' encoder. Install a full build: pkg install ffmpeg" % enc, 501)


class LocalCopy:
    """A path Python can read: the file itself, or a temp copy fetched through root."""

    def __init__(self, path):
        self.src, self.tmp = path, None

    def __enter__(self):
        if arch_of(self.src) or pick(self.src) != "direct":
            self.tmp = os.path.join(app_dir("tmp"), "in_%s%s" % (secrets.token_hex(5), os.path.splitext(self.src)[1]))
            with open(self.tmp, "wb") as f:
                for b in file_chunks(self.src):
                    f.write(b)
            return self.tmp
        return self.src

    def __exit__(self, *a):
        if self.tmp:
            try:
                os.remove(self.tmp)
            except OSError:
                pass


def emit_local_file(cx, folder, name, local_path, mode=0o664):
    """Move a finished temp file into folder under a unique name. -> final path."""
    final = join_path(folder, free_name_any(folder, name, False))
    if not arch_of(folder) and pick(folder, True) == "direct":
        part = join_path(folder, ".fv_out_%s.part" % secrets.token_hex(4))
        try:
            shutil.copyfile(local_path, part)
            os.replace(part, final)
        finally:
            if os.path.exists(part):
                os.remove(part)
    else:
        with open(local_path, "rb") as f:
            write_file_from_chunks(cx, final, iter(lambda: f.read(UPLOAD_CHUNK), b""), mode)
    back = entry_any(final)
    if back is None or back["b"] != os.path.getsize(local_path):
        raise ApiError("The output %s was written but does not match what was produced" % base_of(final))
    return final


# --- APK info: AXML + ARSC parsers ---

def pool_strings(d, off):
    """Strings of a ResStringPool chunk starting at d[off] (UTF-8 or UTF-16)."""
    hdr = struct.unpack_from("<H", d, off + 2)[0]
    count, _, flags, sstart = struct.unpack_from("<IIII", d, off + 8)
    offs = struct.unpack_from("<%dI" % count, d, off + hdr) if count else ()
    utf8 = bool(flags & 0x100)
    out = []
    for o in offs:
        p = off + sstart + o
        try:
            if utf8:
                n = d[p]
                p += 2 if n & 0x80 else 1
                bl = d[p]
                p += 1
                if bl & 0x80:
                    bl = ((bl & 0x7F) << 8) | d[p]
                    p += 1
                out.append(d[p:p + bl].decode("utf-8", "replace"))
            else:
                n = struct.unpack_from("<H", d, p)[0]
                p += 2
                if n & 0x8000:
                    n = ((n & 0x7FFF) << 16) | struct.unpack_from("<H", d, p)[0]
                    p += 2
                out.append(d[p:p + n * 2].decode("utf-16-le", "replace"))
        except (IndexError, struct.error):
            out.append("")
    return out


AXML_IDS = {0x0101021C: "versionName", 0x0101021B: "versionCode", 0x01010001: "label"}


def parse_axml(d):
    """Start elements of a binary AndroidManifest: [(tag, {attr: value})].
    Attribute names come from the resource-id map (they survive obfuscation), values may be '@0xRESID'."""
    if len(d) < 8 or struct.unpack_from("<H", d, 0)[0] != 0x0003:
        raise ValueError("not binary XML")
    pos, strings, resmap, out = 8, [], [], []
    while pos + 8 <= len(d):
        ctype, hsize, csize = struct.unpack_from("<HHI", d, pos)
        if csize < 8:
            break
        if ctype == 0x0001:
            strings = pool_strings(d, pos)
        elif ctype == 0x0180:
            resmap = struct.unpack_from("<%dI" % ((csize - hsize) // 4), d, pos + hsize)
        elif ctype == 0x0102:
            ext = pos + hsize
            _ns_idx, name, astart, asize, acount = struct.unpack_from("<IIHHH", d, ext)
            tag = strings[name] if name < len(strings) else ""
            attrs = {}
            for i in range(acount):
                a = ext + astart + i * asize
                _ans, aname, raw, _, _, dtype, data = struct.unpack_from("<IIIHBBI", d, a)
                key = AXML_IDS.get(resmap[aname] if aname < len(resmap) else 0) or (strings[aname] if aname < len(strings) else "")
                if dtype == 0x03:
                    val = strings[raw] if raw < len(strings) else ""
                elif dtype == 0x01:
                    val = "@0x%08x" % data
                elif dtype in (0x10, 0x11):
                    val = str(data)
                else:
                    val = strings[raw] if 0 <= raw < len(strings) else str(data)
                attrs[key] = val
            out.append((tag, attrs))
        pos += csize
    return out


class Arsc:
    """Just enough of resources.arsc to turn @string references into the default-config text."""

    def __init__(self, d):
        self.d, self.values, self.types = d, [], {}
        hdr = struct.unpack_from("<H", d, 2)[0]
        pos = hdr
        while pos + 8 <= len(d):
            ctype, hsize, csize = struct.unpack_from("<HHI", d, pos)
            if csize < 8:
                break
            if ctype == 0x0001 and not self.values:
                self.values = pool_strings(d, pos)
            elif ctype == 0x0200:
                self.add_package(pos, hsize, csize)
            pos += csize

    def add_package(self, off, hsize, size):
        d = self.d
        pid = struct.unpack_from("<I", d, off + 8)[0]
        pos = off + hsize
        end = off + size
        while pos + 8 <= end:
            ctype, h, cs = struct.unpack_from("<HHI", d, pos)
            if cs < 8:
                break
            if ctype == 0x0201:
                tid, flags, _, count, estart, csz = struct.unpack_from("<BBHIII", d, pos + 8)
                default = not any(d[pos + 20 + 4:pos + 20 + csz])
                self.types.setdefault((pid, tid), []).append((pos, h, flags, count, estart, default))
            pos += cs

    def lookup(self, resid, depth=0):
        if depth > 5:
            return None
        pid, tid, eid = resid >> 24, (resid >> 16) & 0xFF, resid & 0xFFFF
        chunks = sorted(self.types.get((pid, tid), []), key=lambda c: not c[5])
        d = self.d
        for pos, h, flags, count, estart, _ in chunks:
            off = None
            if flags & 1:
                for i in range(count):
                    idx, o = struct.unpack_from("<HH", d, pos + h + i * 4)
                    if idx == eid:
                        off = o * 4
                        break
            elif eid < count:
                o = struct.unpack_from("<I", d, pos + h + eid * 4)[0]
                off = None if o == 0xFFFFFFFF else o
            if off is None:
                continue
            e = pos + estart + off
            eflags = struct.unpack_from("<HH", d, e)[1]
            if eflags & 1:
                continue
            _, _, dtype, data = struct.unpack_from("<HBBI", d, e + 8)
            if dtype == 0x03 and data < len(self.values):
                return self.values[data]
            if dtype == 0x01:
                return self.lookup(data, depth + 1)
        return None


def manifest_info(manifest_bytes, arsc_bytes=None):
    root = {}
    app = {}
    for tag, attrs in parse_axml(manifest_bytes):
        if tag == "manifest" and not root:
            root = attrs
        elif tag == "application" and not app:
            app = attrs
    label = app.get("label", "")
    if label.startswith("@0x") and arsc_bytes:
        try:
            label = Arsc(arsc_bytes).lookup(int(label[1:], 16)) or ""
        except (struct.error, IndexError, ValueError):
            label = ""
    elif label.startswith("@0x"):
        label = ""
    return {"app_name": label, "package": root.get("package", ""), "version_name": root.get("versionName", ""),
            "version_code": root.get("versionCode", "")}


def apk_zip_info(zf):
    """Info from an opened APK zip (AXML first, resources.arsc for a label reference)."""
    arsc = zf.read("resources.arsc") if "resources.arsc" in zf.namelist() else None
    return manifest_info(zf.read("AndroidManifest.xml"), arsc)


def aapt_info(path):
    tool = which_any("aapt2", "aapt")
    if not tool:
        return None
    try:
        out = subprocess.run([tool, "dump", "badging", path], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                             stderr=subprocess.DEVNULL, timeout=30).stdout.decode("utf-8", SE)
    except (OSError, subprocess.SubprocessError):
        return None
    m = re.search(r"package: name='([^']*)' versionCode='([^']*)'(?: versionName='([^']*)')?", out)
    if not m:
        return None
    lab = re.search(r"application-label:'([^']*)'", out) or re.search(r"application-label-[\w-]+:'([^']*)'", out)
    return {"app_name": lab.group(1) if lab else "", "package": m.group(1), "version_code": m.group(2),
            "version_name": m.group(3) or ""}


def bundle_base_apk(zf, package_hint=""):
    names = [n for n in zf.namelist() if n.lower().endswith(".apk")]
    for pref in ("base.apk", "base-master.apk", package_hint + ".apk"):
        for n in names:
            if n.split("/")[-1] == pref:
                return n
    return max(names, key=lambda n: zf.getinfo(n).file_size) if names else None


def file_info_local(path, ext):
    """APK/bundle info from a local file path (resolution order of the spec)."""
    info = aapt_info(path) if ext == "apk" else None
    if info and info["package"]:
        return info
    with zipfile.ZipFile(path) as zf:
        if ext == "xapk" and "manifest.json" in zf.namelist():
            m = json.loads(zf.read("manifest.json").decode("utf-8", "replace"))
            if m.get("package_name"):
                return {"app_name": m.get("name", ""), "package": m.get("package_name", ""),
                        "version_name": str(m.get("version_name", "")), "version_code": str(m.get("version_code", ""))}
        if ext == "apkm" and "info.json" in zf.namelist():
            m = json.loads(zf.read("info.json").decode("utf-8", "replace"))
            if m.get("pname"):
                return {"app_name": m.get("app_name", ""), "package": m.get("pname", ""),
                        "version_name": str(m.get("release_version", "")), "version_code": str(m.get("versioncode", ""))}
        if ext == "apk":
            return apk_zip_info(zf)
        base = bundle_base_apk(zf)
        if base is None:
            raise ValueError("no APK inside")
        with zipfile.ZipFile(io.BytesIO(zf.read(base))) as inner:
            return apk_zip_info(inner)


_apk_cache = {}


def apk_info(path):
    ent = entry_any(path)
    if ent is None:
        raise ApiError("Not found: %s" % path, 404)
    key = (path, ent["b"], ent["m"])
    if key in _apk_cache:
        return _apk_cache[key]
    stem = os.path.splitext(base_of(path))[0]
    try:
        with LocalCopy(path) as local:
            info = file_info_local(local, ext_of(path))
    except (OSError, ValueError, KeyError, struct.error, zipfile.BadZipFile, json.JSONDecodeError):
        info = {"app_name": "", "package": "", "version_name": "", "version_code": ""}
    if not info.get("app_name"):
        info["app_name"] = stem
    if len(_apk_cache) > 2000:
        _apk_cache.clear()
    _apk_cache[key] = info
    return info


def api_apkinfo(paths):
    out = {}
    for p in paths[:200]:
        p = clean_path(p)
        try:
            out[p] = apk_info(p)
        except ApiError:
            out[p] = None
    return {"ok": True, "info": out}


# --- App icons: the real launcher icon of an APK, bundle or installed app (Files list, APK manager) ---
# Reads AndroidManifest.xml and resources.arsc itself (base APK + density splits), so no aapt is needed.
# Bitmap icons are returned as they are; adaptive icons and vector drawables are converted to SVG.

APP_EXTS = (".apk", ".apks", ".xapk", ".xpk", ".apkm", ".apkx")
ICON_BMP = (".png", ".webp", ".jpg", ".jpeg")
ICON_VER = "1"  # bump to drop cached icons made by an older version of this engine
ICON_BLOCK = 1 << 16
ICON_BLOCKS = 256  # blocks cached per file read through root (16 MB)
ICON_MAX_MEMBER = 32 * 1024 * 1024  # biggest resources.arsc / image read out of an APK
ICON_MAX_INNER = 128 * 1024 * 1024  # biggest compressed APK unpacked into memory from a bundle (stored ones are read in place)
IC_MAX_STEPS = 4000  # drawable nodes one icon may visit: real icons need a few dozen, a self-referencing one would never end
ICON_SEM = threading.BoundedSemaphore(2)  # icons are built two at a time: each one costs a few root reads
ICON_EXT = {"image/png": "png", "image/webp": "webp", "image/jpeg": "jpg", "image/gif": "gif", "image/svg+xml": "svg"}
ICON_MIME = {v: k for k, v in ICON_EXT.items()}
IC_FRAMEWORK = "/system/framework/framework-res.apk"


def ic_f32(d):
    return struct.unpack("<f", struct.pack("<I", d & 0xFFFFFFFF))[0]


def ic_i32(d):
    return d - (1 << 32) if d & 0x80000000 else d


_IC_RADIX = (1 / 256.0, 1 / 32768.0, 1 / float(1 << 23), 1 / float(1 << 31))


def ic_cplx(d):
    """Android dimension / fraction word -> float (TypedValue.complexToFloat)."""
    return ic_i32(d & 0xFFFFFF00) * _IC_RADIX[(d >> 4) & 3]


def ic_color(dt, d):
    """('#rrggbb', alpha 0..1) of a colour value."""
    a = 255 if dt in (0x1D, 0x1F) else (d >> 24) & 255
    return ("#%06x" % (d & 0xFFFFFF), a / 255.0)


def ic_n(v):
    """Short number for SVG attributes."""
    s = ("%.4f" % v).rstrip("0").rstrip(".")
    return "0" if s in ("", "-0") else s


_IC_XML = {ord("&"): "&amp;", ord("<"): "&lt;", ord(">"): "&gt;", ord('"'): "&quot;", ord("'"): "&#x27;"}


def ic_esc(s):
    return str(s).translate(_IC_XML)


def ic_mime(b):
    """Image type of the bytes, or None when they are not a bitmap."""
    if not b or len(b) < 12:
        return None
    if b[:8] == b"\x89PNG\r\n\x1a\n":
        return "image/png"
    if b[:4] == b"RIFF" and b[8:12] == b"WEBP":
        return "image/webp"
    if b[:3] == b"\xff\xd8\xff":
        return "image/jpeg"
    if b[:6] in (b"GIF87a", b"GIF89a"):
        return "image/gif"
    return None


class IcPool:
    """Lazy ResStringPool (UTF-8 or UTF-16): a string is decoded only when it is asked for."""

    def __init__(self, b, o):
        self.b = b
        _, hs, _, self.n, _, flags, start, _ = struct.unpack_from("<HHIIIIII", b, o)
        self.offs = struct.unpack_from("<%dI" % self.n, b, o + hs) if self.n else ()
        self.base, self.utf8, self.cache = o + start, bool(flags & 256), {}

    def get(self, i):
        if i in self.cache:
            return self.cache[i]
        r = ""
        if 0 <= i < self.n:
            b, p = self.b, self.base + self.offs[i]
            try:
                if self.utf8:
                    if b[p] & 128:
                        p += 1
                    p += 1
                    n = b[p]
                    if n & 128:
                        n = ((n & 127) << 8) | b[p + 1]
                        p += 1
                    p += 1
                    r = b[p:p + n].decode("utf-8", "replace")
                else:
                    n = struct.unpack_from("<H", b, p)[0]
                    p += 2
                    if n & 32768:
                        n = ((n & 32767) << 16) | struct.unpack_from("<H", b, p)[0]
                        p += 2
                    r = b[p:p + 2 * n].decode("utf-16-le", "replace")
            except (IndexError, struct.error):
                r = ""
        self.cache[i] = r
        return r


class IcArsc:
    """resources.arsc reader for icons: indexes the type chunks and decodes only the entries that are asked for.
    Handles sparse and 16-bit-offset entry tables (Android 15) and compact entries (Android 14)."""

    def __init__(self, b):
        self.b, self.pool, self.idx = b, None, {}
        o = struct.unpack_from("<H", b, 2)[0]
        while o + 8 <= len(b):
            t, h, sz = struct.unpack_from("<HHI", b, o)
            if sz < 8:
                break
            if t == 1 and self.pool is None:
                self.pool = IcPool(b, o)
            elif t == 0x200:
                self._package(o, h, sz)
            o += sz

    def _package(self, o, h, sz):
        b = self.b
        pid = struct.unpack_from("<I", b, o + 8)[0] or 0x7F
        p, end = o + h, min(o + sz, len(b))
        while p + 8 <= end:
            t, _, s2 = struct.unpack_from("<HHI", b, p)
            if s2 < 8:
                break
            if t == 0x201:
                self.idx.setdefault((pid, b[p + 8]), []).append(p)
            p += s2

    def config(self, c):
        """(language, density, sdk, night) of the ResTable_config at offset c."""
        b = self.b
        size = struct.unpack_from("<I", b, c)[0]
        lg = b[c + 8:c + 10]
        lang = "" if lg == b"\0\0" else (lg.decode("latin1") if lg[0] < 128 else "xx")
        den = struct.unpack_from("<H", b, c + 14)[0] if size >= 16 else 0
        sdk = struct.unpack_from("<H", b, c + 24)[0] if size >= 26 else 0
        night = size >= 30 and (b[c + 29] & 0x30) == 0x20
        return (lang, den, sdk, night)

    def lookup(self, rid):
        """Every configuration's value of a resource id: [(config, data_type, data, string_or_None)]."""
        b, out, e = self.b, [], rid & 0xFFFF
        for ch in self.idx.get((rid >> 24, (rid >> 16) & 255), ()):
            try:
                h = struct.unpack_from("<H", b, ch + 2)[0]
                fl = b[ch + 9]
                cnt, st = struct.unpack_from("<II", b, ch + 12)
                arr, off = ch + h, None
                if fl & 1:  # sparse: (index, offset/4) pairs
                    lo, hi = 0, cnt - 1
                    while lo <= hi:
                        mid = (lo + hi) // 2
                        ix, of = struct.unpack_from("<HH", b, arr + 4 * mid)
                        if ix == e:
                            off = of * 4
                            break
                        if ix < e:
                            lo = mid + 1
                        else:
                            hi = mid - 1
                elif e < cnt:
                    if fl & 2:  # 16-bit offsets (Android 15)
                        of = struct.unpack_from("<H", b, arr + 2 * e)[0]
                        if of != 0xFFFF:
                            off = of * 4
                    else:
                        of = struct.unpack_from("<I", b, arr + 4 * e)[0]
                        if of != 0xFFFFFFFF:
                            off = of
                if off is None:
                    continue
                p = ch + st + off
                esz, efl = struct.unpack_from("<HH", b, p)
                if efl & 8:  # compact entry (Android 14)
                    dt, d = efl >> 8, struct.unpack_from("<I", b, p + 4)[0]
                elif efl & 1:  # bag (style / array / plural): never an icon
                    continue
                else:
                    dt, d = b[p + esz + 3], struct.unpack_from("<I", b, p + esz + 4)[0]
                sv = self.pool.get(d) if dt == 3 and self.pool else None
                out.append((self.config(ch + 20), dt, d, sv))
            except (struct.error, IndexError):
                continue
        return out


# android attribute ids -> names (used when the xml string names are stripped or obfuscated)
IC_AID = {0x01010001: "label", 0x01010002: "icon", 0x01010003: "name", 0x0101052C: "roundIcon",
          0x0101021B: "versionCode", 0x0101021C: "versionName", 0x01010199: "drawable",
          0x01010119: "src", 0x010101A5: "color", 0x01010159: "width", 0x01010155: "height",
          0x01010402: "viewportWidth", 0x01010403: "viewportHeight", 0x01010404: "fillColor",
          0x01010405: "pathData", 0x01010406: "strokeColor", 0x01010407: "strokeWidth"}


class IcNode:
    __slots__ = ("tag", "a", "kids")

    def __init__(self, tag):
        self.tag, self.a, self.kids = tag, {}, []


def ic_axml(b):
    """Compiled Android XML -> IcNode tree. Attributes: name -> (data_type, data, string_or_None)."""
    if not b or len(b) < 8:
        return None
    t0, hs = struct.unpack_from("<HH", b, 0)
    if t0 != 3:
        return None
    o, pool, ids, root, stack = hs, None, (), None, []
    while o + 8 <= len(b):
        t, h, sz = struct.unpack_from("<HHI", b, o)
        if sz < 8:
            break
        if t == 1:
            pool = IcPool(b, o)
        elif t == 0x180:
            ids = struct.unpack_from("<%dI" % ((sz - h) // 4), b, o + h)
        elif t == 0x102 and pool:
            _, nm, ast, asz, acnt = struct.unpack_from("<IIHHH", b, o + h)
            n = IcNode(pool.get(nm))
            asz = asz if asz >= 20 else 20
            p = o + h + ast
            for i in range(acnt):
                try:
                    _, an, raw, _, _, dt, d = struct.unpack_from("<IIIHBBI", b, p + i * asz)
                except struct.error:
                    break
                name = IC_AID.get(ids[an]) if an < len(ids) else None
                name = name or pool.get(an)
                sv = pool.get(raw) if raw != 0xFFFFFFFF else (pool.get(d) if dt == 3 else None)
                n.a[name] = (dt, d, sv)
            if stack:
                stack[-1].kids.append(n)
            elif root is None:
                root = n
            stack.append(n)
        elif t == 0x103:
            if stack:
                stack.pop()
        o += sz
    return root


class IcBundle:
    """The zip files of one app (base APK + density splits), searched in order; framework-res.apk answers the rest."""

    def __init__(self):
        self.z, self._ar = [], None

    def add(self, z):
        self.z.append(z)

    def names(self):
        out = set()
        for z in self.z:
            out.update(z.NameToInfo)
        return out

    def read(self, n):
        for z in self.z:
            if n in z.NameToInfo:
                return ic_zread(z, n)
        return ic_fw_read(n)

    def arscs(self):
        if self._ar is None:
            self._ar = []
            for z in self.z:
                if "resources.arsc" in z.NameToInfo:
                    try:
                        self._ar.append(IcArsc(ic_zread(z, "resources.arsc")))
                    except (ApiError, OSError):
                        raise
                    except Exception as e:  # noqa - a table this engine cannot read: the other zips may still answer
                        dbg("icon: resources.arsc not readable: %r" % (e,))
        return self._ar

    def lookup(self, rid):
        if rid >> 24 == 1:  # @android:...
            fw = ic_framework()
            return fw.lookup(rid) if fw else []
        out = []
        for a in self.arscs():
            out += a.lookup(rid)
        return out

    def pick(self):
        """Last resort when the manifest names no usable icon: the best looking launcher bitmap by file name."""
        dens = (("xxxhdpi", 6), ("xxhdpi", 5), ("xhdpi", 4), ("hdpi", 3), ("mdpi", 2), ("ldpi", 1))
        best, bs = None, 0
        for z in self.z:
            for i in z.infolist():
                low = i.filename.lower()
                if not low.startswith("res/") or not low.endswith((".png", ".webp")) or low.endswith(".9.png"):
                    continue
                sc = (40 * ("launcher" in low) + 20 * ("icon" in low) + 15 * ("mipmap" in low)
                      - 60 * any(w in low for w in ("notif", "stat_", "small", "background", "badge", "mono"))
                      - 25 * ("foreground" in low) - 8 * ("round" in low))
                if sc <= 0:
                    continue
                sc += 2 * next((v for k, v in dens if k in low), 0) + min(i.file_size, 50000) / 5e4
                if sc > bs:
                    best, bs = i.filename, sc
        return best

    def close(self):
        for z in self.z:
            ic_close(z)


def ic_svg(vb, w=192):
    return f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="{vb}" width="{w}" height="{w}">'


class IcRes:
    """Resolves resource references to drawables: bitmaps stay bitmaps, XML drawables (adaptive icon, vector,
    layer-list, shape, inset ...) are drawn as SVG. Anything unreadable is skipped, never fatal."""

    def __init__(self, bundle):
        self.b, self.n, self.defs, self.how, self.err, self.steps = bundle, 0, [], "", "", 0

    def tick(self):
        self.steps += 1
        if self.steps > IC_MAX_STEPS:
            raise ValueError("drawable is too complex")

    def nid(self, prefix):
        self.n += 1
        return f"{prefix}{self.n}"

    def look(self, rid):
        try:
            return self.b.lookup(rid)
        except (ApiError, OSError):
            raise
        except Exception as e:  # noqa - a broken table entry: treat the resource as missing
            self.err = f"lookup {rid:#x}: {e}"
            return []

    # -- simple values
    def val(self, a, depth=0):
        """Follow references until a literal: (data_type, data, string_or_None)."""
        if not a:
            return (0, 0, None)
        dt, d, sv = a
        while dt in (1, 7) and d and depth < 10:
            c = self.look(d)
            if not c:
                return (0, 0, None)
            c.sort(key=lambda x: (x[0][3], x[0][0] != "", x[0][1] not in (0, 0xFFFF, 0xFFFE)))
            _, dt, d, sv = c[0]
            depth += 1
        return (dt, d, sv)

    def num(self, n, name, dflt=0.0):
        a = n.a.get(name) if n is not None else None
        if not a:
            return dflt
        dt, d, sv = self.val(a)
        if dt == 4:
            return ic_f32(d)
        if dt in (5, 6):
            return ic_cplx(d)
        if dt in (0x10, 0x11, 0x12):
            return float(ic_i32(d))
        if dt == 3 and sv:
            try:
                return float(re.sub(r"[a-z%]+$", "", sv.strip()))
            except ValueError:
                pass
        return dflt

    def text(self, n, name):
        a = n.a.get(name) if n is not None else None
        if not a:
            return None
        dt, d, sv = self.val(a)
        return sv if dt == 3 else None

    # -- drawable candidates in preference order
    def cands(self, rid):
        """Every configuration of a drawable resource, best first: high-density bitmaps, XML (newest sdk first), the rest."""
        c = self.look(rid)
        day = [x for x in c if not x[0][3]] or c
        c = [x for x in day if x[0][0] == ""] or day

        def dens(x):
            return {0: 160, 0xFFFF: 480, 0xFFFE: 2000}.get(x[0][1], x[0][1])

        def is_bmp(x):
            return bool(x[3]) and x[3].lower().endswith(ICON_BMP) and not x[3].lower().endswith(".9.png")

        def is_xml(x):
            return bool(x[3]) and x[3].lower().endswith(".xml")

        bm = sorted([x for x in c if is_bmp(x)], key=dens, reverse=True)
        xm = sorted([x for x in c if is_xml(x)], key=lambda x: (-x[0][2], -dens(x)))
        rest = [x for x in c if not is_bmp(x) and not is_xml(x)]
        return [x for x in bm if dens(x) >= 320] + xm + [x for x in bm if dens(x) < 320] + rest

    def icon(self, rid, depth=0):
        """(bytes, mime) of the best drawable behind a resource id, or None."""
        for (_, dt, d, sv) in self.cands(rid):
            try:
                if sv and sv.lower().endswith(ICON_BMP):
                    b = self.b.read(sv)
                    m = ic_mime(b)
                    if m:
                        self.how = "bitmap " + sv
                        return b, m
                elif sv and sv.lower().endswith(".xml"):
                    svg = self.top(sv)
                    if svg:
                        self.how = "svg from " + sv
                        return svg.encode(), "image/svg+xml"
                elif dt in (1, 7) and d and depth < 6:
                    r = self.icon(d, depth + 1)
                    if r:
                        return r
                elif 0x1C <= dt <= 0x1F:
                    c, o = ic_color(dt, d)
                    self.how = "color"
                    return (ic_svg("0 0 108 108") + f'<rect width="108" height="108" rx="22" fill="{c}" '
                            f'fill-opacity="{ic_n(o)}"/></svg>').encode(), "image/svg+xml"
            except (ApiError, OSError):
                raise
            except Exception as e:  # noqa - this candidate cannot be read: try the next one
                self.err = f"{type(e).__name__}: {e}"
        return None

    def top(self, path):
        """SVG text of an XML drawable file (adaptive icon, vector, layer-list, shape ...), or None."""
        n = ic_axml(self.b.read(path))
        if n is None:
            return None
        self.defs = []
        if n.tag == "adaptive-icon":
            bg = fg = ""
            for k in n.kids:
                if k.tag == "background":
                    bg = self.layer(k, (0, 0, 108, 108))
                elif k.tag == "foreground":
                    fg = self.layer(k, (0, 0, 108, 108))
            if not bg and not fg:
                return None
            bg = bg or '<rect width="108" height="108" fill="#ffffff"/>'
            m = self.nid("m")
            return (ic_svg("18 18 72 72") + f'<defs><clipPath id="{m}"><rect x="18" y="18" width="72" '
                    f'height="72" rx="16"/></clipPath>{"".join(self.defs)}</defs>'
                    f'<g clip-path="url(#{m})">{bg}{fg}</g></svg>')
        if n.tag == "vector":
            vw, vh = self.vsize(n)
            body = self.vbody(n)
            if not body:
                return None
            return ic_svg(f"0 0 {ic_n(vw)} {ic_n(vh)}") + f'<defs>{"".join(self.defs)}</defs>{body}</svg>'
        body = self.node(n, (0, 0, 108, 108))
        if not body:
            return None
        return ic_svg("0 0 108 108") + f'<defs>{"".join(self.defs)}</defs>{body}</svg>'

    # -- generic drawables drawn into a box (x, y, w, h)
    def layer(self, k, box):
        a = k.a.get("drawable")
        if a:
            return self.draw(a, box)
        for c in k.kids:
            r = self.node(c, box)
            if r:
                return r
        return ""

    def rect(self, box, c):
        x, y, w, h = box
        op = f' fill-opacity="{ic_n(c[1])}"' if c[1] < 1 else ""
        return f'<rect x="{ic_n(x)}" y="{ic_n(y)}" width="{ic_n(w)}" height="{ic_n(h)}" fill="{c[0]}"{op}/>'

    def draw(self, a, box, depth=0):
        if not a or depth > 8:
            return ""
        self.tick()
        dt, d, sv = a
        if 0x1C <= dt <= 0x1F:
            return self.rect(box, ic_color(dt, d))
        if dt == 3 and sv:
            return self.file(sv, box, depth)
        if dt in (1, 7) and d:
            for x in self.cands(d):
                try:
                    r = self.draw(x[1:], box, depth + 1)
                except (ApiError, OSError):
                    raise
                except Exception as e:  # noqa - this candidate cannot be drawn: try the next one
                    self.err = f"{type(e).__name__}: {e}"
                    r = ""
                if r:
                    return r
        return ""

    def file(self, sv, box, depth=0):
        low = sv.lower()
        if low.endswith(ICON_BMP):
            b = self.b.read(sv)
            m = ic_mime(b)
            if not m:
                return ""
            x, y, w, h = box
            return (f'<image x="{ic_n(x)}" y="{ic_n(y)}" width="{ic_n(w)}" height="{ic_n(h)}" '
                    f'preserveAspectRatio="none" href="data:{m};base64,{base64.b64encode(b).decode()}"/>')
        if low.endswith(".xml"):
            return self.node(ic_axml(self.b.read(sv)), box, depth + 1)
        return ""

    def child(self, n, box, depth):
        a = n.a.get("drawable")
        if a:
            return self.draw(a, box, depth + 1)
        for k in n.kids:
            r = self.node(k, box, depth + 1)
            if r:
                return r
        return ""

    def node(self, n, box, depth=0):
        if n is None or depth > 12:
            return ""
        self.tick()
        t = n.tag
        x, y, w, h = box
        if t == "vector":
            return self.vec(n, box)
        if t in ("bitmap", "nine-patch"):
            return self.draw(n.a.get("src"), box, depth)
        if t == "color":
            v = self.val(n.a.get("color"))
            return self.rect(box, ic_color(v[0], v[1])) if 0x1C <= v[0] <= 0x1F else ""
        if t == "inset":
            sc = w / 108.0

            def ins(nm, side):
                a = n.a.get(nm) or n.a.get("inset")
                if not a:
                    return 0.0
                dt, d, _ = self.val(a)
                if dt == 6:
                    return ic_cplx(d) * side
                if dt == 5:
                    return ic_cplx(d) * sc
                return 0.0
            lf, tp, rt, bt = ins("insetLeft", w), ins("insetTop", h), ins("insetRight", w), ins("insetBottom", h)
            return self.child(n, (x + lf, y + tp, max(w - lf - rt, 1), max(h - tp - bt, 1)), depth)
        if t == "layer-list":
            out, sc = "", w / 108.0
            for it in n.kids:
                if it.tag != "item":
                    continue
                lf = (self.num(it, "left") or self.num(it, "start")) * sc
                tp = self.num(it, "top") * sc
                rt = (self.num(it, "right") or self.num(it, "end")) * sc
                bt = self.num(it, "bottom") * sc
                out += self.child(it, (x + lf, y + tp, max(w - lf - rt, 1), max(h - tp - bt, 1)), depth)
            return out
        if t in ("selector", "level-list", "animated-selector", "animation-list", "transition", "ripple"):
            for it in n.kids:
                if it.tag == "item":
                    r = self.child(it, box, depth)
                    if r:
                        return r
            return ""
        if t in ("rotate", "scale", "clip", "animated-vector", "animated-rotate", "layer", "item"):
            return self.child(n, box, depth)
        if t == "adaptive-icon":
            out = ""
            for k in n.kids:
                if k.tag in ("background", "foreground"):
                    out += self.layer(k, box)
            return out
        if t == "shape":
            return self.shape(n, box)
        return ""

    def colorattr(self, n, nm):
        a = n.a.get(nm)
        if not a:
            return None
        dt, d, sv = self.val(a)
        if 0x1C <= dt <= 0x1F:
            return ic_color(dt, d)
        if dt == 3 and sv and sv.lower().endswith(".xml"):
            c = self.cc(ic_axml(self.b.read(sv)))
            return c if c and not c[0].startswith("url") else None
        return None

    def shape(self, n, box):
        x, y, w, h = box
        kind, fill, rx = int(self.num(n, "shape", 0)), None, 0.0
        for k in n.kids:
            if k.tag == "solid":
                fill = self.colorattr(k, "color")
            elif k.tag == "gradient":
                fill = self.sgrad(k)
            elif k.tag == "corners":
                rx = self.num(k, "radius") * w / 108.0
        if not fill:
            return ""
        c, o = fill
        op = f' fill-opacity="{ic_n(o)}"' if o < 1 else ""
        if kind == 1:
            return (f'<ellipse cx="{ic_n(x + w / 2)}" cy="{ic_n(y + h / 2)}" rx="{ic_n(w / 2)}" ry="{ic_n(h / 2)}" '
                    f'fill="{c}"{op}/>')
        return (f'<rect x="{ic_n(x)}" y="{ic_n(y)}" width="{ic_n(w)}" height="{ic_n(h)}" rx="{ic_n(rx)}" '
                f'fill="{c}"{op}/>')

    def stops(self, st):
        return "".join(f'<stop offset="{ic_n(o)}" stop-color="{c}" stop-opacity="{ic_n(a)}"/>' for o, (c, a) in st)

    def sgrad(self, k):  # <shape><gradient>, bounding-box units
        st = [(o, self.colorattr(k, nm)) for o, nm in ((0, "startColor"), (0.5, "centerColor"), (1, "endColor"))]
        st = [x for x in st if x[1]]
        if not st:
            return None
        if len(st) == 1:
            return st[0][1]
        gid = self.nid("g")
        if int(self.num(k, "type", 0)) == 1:
            self.defs.append(f'<radialGradient id="{gid}" cx="{ic_n(self.num(k, "centerX", .5))}" '
                             f'cy="{ic_n(self.num(k, "centerY", .5))}" r="0.5">{self.stops(st)}</radialGradient>')
        else:
            ang = math.radians(self.num(k, "angle", 0))
            dx, dy = math.cos(ang) / 2, -math.sin(ang) / 2
            self.defs.append(f'<linearGradient id="{gid}" x1="{ic_n(.5 - dx)}" y1="{ic_n(.5 - dy)}" '
                             f'x2="{ic_n(.5 + dx)}" y2="{ic_n(.5 + dy)}">{self.stops(st)}</linearGradient>')
        return (f"url(#{gid})", 1.0)

    # -- vector drawable -> svg
    def vsize(self, n):
        vw = self.num(n, "viewportWidth", 0) or self.num(n, "width", 24) or 24
        vh = self.num(n, "viewportHeight", 0) or self.num(n, "height", 24) or 24
        return vw, vh

    def vec(self, n, box):
        x, y, w, h = box
        vw, vh = self.vsize(n)
        body = self.vbody(n)
        if not body:
            return ""
        return (f'<svg x="{ic_n(x)}" y="{ic_n(y)}" width="{ic_n(w)}" height="{ic_n(h)}" '
                f'viewBox="0 0 {ic_n(vw)} {ic_n(vh)}" preserveAspectRatio="none">{body}</svg>')

    def vbody(self, n):
        body = self.vgrp(n.kids)
        al = self.num(n, "alpha", 1)
        if body and al < 1:
            body = f'<g opacity="{ic_n(al)}">{body}</g>'
        return body

    def vgrp(self, kids):
        out, close = [], 0
        for k in kids:
            if k.tag == "group":
                inner = self.vgrp(k.kids)
                if inner:
                    out.append(f"<g{self.tf(k)}>{inner}</g>")
            elif k.tag == "path":
                out.append(self.vpath(k))
            elif k.tag == "clip-path":
                d = self.text(k, "pathData")
                if d:
                    cid = self.nid("c")
                    self.defs.append(f'<clipPath id="{cid}"><path d="{ic_esc(d)}"/></clipPath>')
                    out.append(f'<g clip-path="url(#{cid})">')
                    close += 1
        return "".join(out) + "</g>" * close

    def tf(self, k):
        r = self.num(k, "rotation", 0)
        px, py = self.num(k, "pivotX", 0), self.num(k, "pivotY", 0)
        sx, sy = self.num(k, "scaleX", 1), self.num(k, "scaleY", 1)
        tx, ty = self.num(k, "translateX", 0), self.num(k, "translateY", 0)
        if not (r or sx != 1 or sy != 1 or tx or ty):
            return ""
        return (f' transform="translate({ic_n(tx + px)} {ic_n(ty + py)}) rotate({ic_n(r)}) '
                f'scale({ic_n(sx)} {ic_n(sy)}) translate({ic_n(-px)} {ic_n(-py)})"')

    def paint(self, k, name):
        a = k.a.get(name)
        if not a:
            return None
        dt, d, sv = self.val(a)
        if 0x1C <= dt <= 0x1F:
            c = ic_color(dt, d)
            return c if c[1] > 0 else None
        if dt == 3 and sv and sv.lower().endswith(".xml"):
            return self.cc(ic_axml(self.b.read(sv)))
        if dt == 2:  # ?attr theme colour: unknown here
            return ("#808080", 1.0)
        return None

    def cc(self, n):  # complex colour: selector or gradient
        if n is None:
            return None
        if n.tag == "selector":
            for it in n.kids:
                if it.tag == "item" and it.a.get("color"):
                    v = self.val(it.a["color"])
                    if 0x1C <= v[0] <= 0x1F:
                        c, o = ic_color(v[0], v[1])
                        return (c, o * self.num(it, "alpha", 1))
            return None
        if n.tag != "gradient":
            return None
        st = []
        for it in n.kids:
            if it.tag == "item" and it.a.get("color"):
                v = self.val(it.a["color"])
                if 0x1C <= v[0] <= 0x1F:
                    st.append((self.num(it, "offset", 0), ic_color(v[0], v[1])))
        if not st:
            st = [(o, self.colorattr(n, nm)) for o, nm in ((0, "startColor"), (0.5, "centerColor"), (1, "endColor"))]
            st = [x for x in st if x[1]]
        if not st:
            return None
        if len(st) == 1:
            return st[0][1]
        typ = int(self.num(n, "type", 0))
        if typ == 2:  # sweep: no SVG equivalent, use the middle colour
            return st[len(st) // 2][1]
        gid = self.nid("g")
        spm = {1: ' spreadMethod="repeat"', 2: ' spreadMethod="reflect"'}.get(int(self.num(n, "tileMode", 0)), "")
        if typ == 1:
            self.defs.append(f'<radialGradient id="{gid}" gradientUnits="userSpaceOnUse" '
                             f'cx="{ic_n(self.num(n, "centerX"))}" cy="{ic_n(self.num(n, "centerY"))}" '
                             f'r="{ic_n(self.num(n, "gradientRadius", 1) or 1)}"{spm}>{self.stops(st)}</radialGradient>')
        else:
            self.defs.append(f'<linearGradient id="{gid}" gradientUnits="userSpaceOnUse" '
                             f'x1="{ic_n(self.num(n, "startX"))}" y1="{ic_n(self.num(n, "startY"))}" '
                             f'x2="{ic_n(self.num(n, "endX"))}" y2="{ic_n(self.num(n, "endY"))}"{spm}>{self.stops(st)}</linearGradient>')
        return (f"url(#{gid})", 1.0)

    def vpath(self, k):
        d = self.text(k, "pathData")
        if not d:
            return ""
        at = [f'd="{ic_esc(d)}"']
        f = self.paint(k, "fillColor")
        if f:
            c, o = f
            o *= self.num(k, "fillAlpha", 1)
            at.append(f'fill="{c}"')
            if o < 1:
                at.append(f'fill-opacity="{ic_n(o)}"')
            if int(self.num(k, "fillType", 0)) == 1:
                at.append('fill-rule="evenodd"')
        else:
            at.append('fill="none"')
        st, sw = self.paint(k, "strokeColor"), self.num(k, "strokeWidth", 0)
        if st and sw > 0:
            c, o = st
            o *= self.num(k, "strokeAlpha", 1)
            at += [f'stroke="{c}"', f'stroke-width="{ic_n(sw)}"']
            if o < 1:
                at.append(f'stroke-opacity="{ic_n(o)}"')
            cap = {1: "round", 2: "square"}.get(int(self.num(k, "strokeLineCap", 0)))
            join = {1: "round", 2: "bevel"}.get(int(self.num(k, "strokeLineJoin", 0)))
            if cap:
                at.append(f'stroke-linecap="{cap}"')
            if join:
                at.append(f'stroke-linejoin="{join}"')
            at.append(f'stroke-miterlimit="{ic_n(self.num(k, "strokeMiterLimit", 4))}"')
        return "<path " + " ".join(at) + "/>"


# -- reading APKs: directly, through root in blocks, or in place inside a bundle --

def ic_zread(z, name, limit=ICON_MAX_MEMBER):
    """Bytes of a zip member. Also works on protected APKs (bogus encryption flag, broken local headers)."""
    info = z.getinfo(name)  # KeyError when the member does not exist
    if info.file_size > limit:
        raise ValueError("%s is too big (%d bytes)" % (name, info.file_size))
    try:
        return z.read(name)
    except Exception:  # noqa - decode the raw member by hand
        fp = z.fp
        fp.seek(info.header_offset)
        head = fp.read(30)
        if head[:4] != b"PK\x03\x04":
            raise
        n, e = struct.unpack("<HH", head[26:30])
        fp.seek(info.header_offset + 30 + n + e)
        raw = fp.read(info.compress_size)
        if info.compress_type == 0:
            return raw
        try:
            return zlib.decompressobj(-15).decompress(raw)
        except zlib.error:
            return raw


class IcRemote:
    """Seekable read-only file for a path Python cannot open itself. Blocks are fetched through root (dd) or the
    androidfs reader, in runs, with a small cache, so zipfile only pulls the parts of a big APK it really needs."""

    def __init__(self, path, size=None):
        self.p, self.i, self.cache = path, 0, collections.OrderedDict()
        self.arch = arch_of(path)
        if size is None:
            ent = follow_entry(entry_any(path))
            size = ent["b"] if ent else 0
        self.n = int(size or 0)
        if self.n <= 0:
            raise OSError(errno.ENOENT, "cannot stat " + path)

    def seekable(self):
        return True

    def readable(self):
        return True

    def tell(self):
        return self.i

    def close(self):
        self.cache.clear()

    def seek(self, off, whence=0):
        pos = (off, self.i + off, self.n + off)[whence]
        if pos < 0:
            raise OSError(errno.EINVAL, "negative seek")
        self.i = pos
        return pos

    def _fetch(self, first, count):
        if self.arch:
            return b"".join(file_chunks(self.p, first * ICON_BLOCK, count * ICON_BLOCK))
        _, out, _ = rsh("dd if=%s bs=%d skip=%d count=%d 2>/dev/null" % (q(self.p), ICON_BLOCK, first, count), timeout=180)
        return out

    def read(self, k=-1):
        if self.i >= self.n:
            return b""
        k = self.n - self.i if k is None or k < 0 else min(k, self.n - self.i)
        b0, b1 = self.i // ICON_BLOCK, (self.i + k - 1) // ICON_BLOCK
        off = self.i - b0 * ICON_BLOCK
        if b1 - b0 > 64:  # a big read (a whole member): one fetch, nothing cached
            data = self._fetch(b0, b1 - b0 + 1)[off:off + k]
            self.i += len(data)
            return data
        miss = [b for b in range(b0, b1 + 1) if b not in self.cache]
        i = 0
        while i < len(miss):  # missing blocks in runs: one root call per run
            j = i
            while j + 1 < len(miss) and miss[j + 1] == miss[j] + 1:
                j += 1
            first, count = miss[i], j - i + 1
            data = self._fetch(first, count)
            for x in range(count):
                self.cache[first + x] = data[x * ICON_BLOCK:(x + 1) * ICON_BLOCK]
            i = j + 1
        data = b"".join(self.cache.get(b, b"") for b in range(b0, b1 + 1))[off:off + k]
        for b in range(b0, b1 + 1):
            if b in self.cache:
                self.cache.move_to_end(b)
        while len(self.cache) > ICON_BLOCKS:
            self.cache.popitem(last=False)
        self.i += len(data)
        return data


class IcSlice:
    """Read-only window [off, off+n) of another seekable file: lets zipfile open a STORED APK inside a bundle in place."""

    def __init__(self, fp, off, n):
        self.fp, self.off, self.n, self.i = fp, off, n, 0

    def seekable(self):
        return True

    def readable(self):
        return True

    def tell(self):
        return self.i

    def close(self):
        pass

    def seek(self, off, whence=0):
        pos = (off, self.i + off, self.n + off)[whence]
        if pos < 0:
            raise OSError(errno.EINVAL, "negative seek")
        self.i = pos
        return pos

    def read(self, k=-1):
        if self.i >= self.n:
            return b""
        k = self.n - self.i if k is None or k < 0 else min(k, self.n - self.i)
        self.fp.seek(self.off + self.i)
        data = self.fp.read(k)
        self.i += len(data)
        return data


def ic_open(path, size=None):
    """ZipFile over an APK or bundle: opened directly when Python can read it, else through root block reads."""
    if not arch_of(path) and pick(path) == "direct":
        return zipfile.ZipFile(path)
    return zipfile.ZipFile(IcRemote(path, size))


def ic_close(z):
    fp = z.fp
    try:
        z.close()
    except (OSError, ValueError):
        pass
    if isinstance(fp, IcRemote):
        fp.close()


def ic_inner_zip(z, name):
    """An APK held inside a bundle, opened as a zip of its own: in place when STORED, else unpacked into memory."""
    info = z.getinfo(name)
    if info.compress_type == zipfile.ZIP_STORED:
        fp = z.fp
        fp.seek(info.header_offset)
        head = fp.read(30)
        if head[:4] == b"PK\x03\x04":
            n, e = struct.unpack("<HH", head[26:30])
            return zipfile.ZipFile(IcSlice(fp, info.header_offset + 30 + n + e, info.file_size))
    return zipfile.ZipFile(io.BytesIO(ic_zread(z, name, ICON_MAX_INNER)))


_ic_fw = {"arsc": None, "zip": None, "t": 0.0}
_ic_fw_lock = threading.Lock()


def ic_framework():
    """resources.arsc of framework-res.apk (for @android: references), loaded once. None when it cannot be read."""
    with _ic_fw_lock:
        if _ic_fw["arsc"] is None and time.time() - _ic_fw["t"] > 120:
            _ic_fw["t"] = time.time()
            try:
                z = ic_open(IC_FRAMEWORK)
                _ic_fw["arsc"], _ic_fw["zip"] = IcArsc(ic_zread(z, "resources.arsc")), z
            except Exception as e:  # noqa - the icon engine must never break the file list
                dbg("icon: framework-res not loaded: %r" % (e,))
        return _ic_fw["arsc"]


def ic_fw_read(name):
    if ic_framework() is not None:
        with _ic_fw_lock:
            z = _ic_fw["zip"]
            if name in z.NameToInfo:
                return ic_zread(z, name)
    raise KeyError(name)


def ic_splits(base):
    """Density splits next to an installed-style base.apk: the icon bitmaps often live in them."""
    if base_of(base) != "base.apk":
        return []
    d = parent_of(base)
    try:
        names = dir_names(d)
    except (ApiError, OSError):
        return []
    return sorted(join_path(d, n) for n in names if n.startswith("split_") and n.endswith(".apk") and "dpi" in n)


# -- which icon does an APK show --

def ic_is_launcher(node, R):
    for f in node.kids:
        if f.tag != "intent-filter":
            continue
        acts = {R.text(x, "name") for x in f.kids if x.tag == "action"}
        cats = {R.text(x, "name") for x in f.kids if x.tag == "category"}
        if "android.intent.action.MAIN" in acts and (
                "android.intent.category.LAUNCHER" in cats or "android.intent.category.LEANBACK_LAUNCHER" in cats):
            return True
    return False


def ic_apk_icon(B):
    """(data, mime, how) of the launcher icon of the app held by the bundle, or None."""
    root = ic_axml(B.read("AndroidManifest.xml"))
    if root is None:
        raise ValueError("manifest is not binary xml")
    R = IcRes(B)
    app = next((k for k in root.kids if k.tag == "application"), None)
    launcher = None
    if app is not None:
        for k in app.kids:
            if k.tag in ("activity", "activity-alias") and ic_is_launcher(k, R):
                launcher = k
                break
    for node, name in ((launcher, "icon"), (app, "icon"), (launcher, "roundIcon"), (app, "roundIcon")):
        a = node.a.get(name) if node is not None else None
        if a and a[0] in (1, 7) and a[1]:
            icon = R.icon(a[1])
            if icon:
                return icon[0], icon[1], R.how
    p = B.pick()  # the manifest names no usable icon: guess one by file name
    if p:
        data = B.read(p)
        if ic_mime(data):
            return data, ic_mime(data), "guessed " + p
    if R.err:
        dbg("icon: no icon (%s)" % R.err)
    return None


def ic_container_icon(z):
    """Icon of an xapk / apks / apkm / xpk bundle: the picture it carries, else the icon of the APK inside."""
    n = z.NameToInfo
    for jn in ("manifest.json", "info.json", "meta.sai_v2.json", "meta.sai_v1.json"):
        if jn not in n:
            continue
        try:
            j = json.loads(ic_zread(z, jn).decode("utf-8-sig", "replace"))
        except ValueError:
            continue
        pic = j.get("icon") if isinstance(j, dict) else None
        if isinstance(pic, str) and pic in n:
            data = ic_zread(z, pic)
            if ic_mime(data):
                return data, ic_mime(data), "container " + pic
    if "icon.png" in n:
        data = ic_zread(z, "icon.png")
        if ic_mime(data):
            return data, ic_mime(data), "container icon.png"
    apks = [x for x in n if x.lower().endswith(".apk")]
    if not apks:
        return None
    apks.sort(key=lambda x: ("base" not in os.path.basename(x).lower(),
                             os.path.basename(x).startswith(("split_", "config.")), -n[x].file_size))
    B = IcBundle()
    try:
        B.add(ic_inner_zip(z, apks[0]))
        for x in apks[1:]:
            if "dpi" in os.path.basename(x) and n[x].file_size < 40e6:
                try:
                    B.add(ic_inner_zip(z, x))
                except (ApiError, OSError):
                    raise
                except Exception as e:  # noqa - an unreadable density split only costs a better bitmap
                    dbg("icon: split %s not readable: %r" % (x, e))
        return ic_apk_icon(B)
    finally:
        B.close()


def ic_compute(path, size=None):
    """(data, mime, how) read out of an APK or bundle file, or None when it shows no icon."""
    z = ic_open(path, size)
    B = IcBundle()
    try:
        if "AndroidManifest.xml" in z.NameToInfo:  # a plain APK, maybe with density splits next to it
            B.add(z)
            for x in ic_splits(path):
                try:
                    B.add(ic_open(x))
                except (ApiError, OSError):
                    raise
                except Exception as e:  # noqa - an unreadable density split only costs a better bitmap
                    dbg("icon: split %s not readable: %r" % (x, e))
            return ic_apk_icon(B)
        return ic_container_icon(z)
    finally:
        B.close()
        ic_close(z)


# -- cache on disk: one file per APK version, "no icon" is remembered too --

def ic_cache_get(key):
    """(data, mime) of a cached icon, () for a remembered 'no icon', None when nothing is cached."""
    d = app_dir("icons")
    for ext, mime in ICON_MIME.items():
        f = os.path.join(d, "%s.%s" % (key, ext))
        if os.path.isfile(f):
            try:
                with open(f, "rb") as fh:
                    return fh.read(), mime
            except OSError:
                return None
    return () if os.path.isfile(os.path.join(d, key + ".none")) else None


def ic_cache_put(key, data, mime):
    f = os.path.join(app_dir("icons"), "%s.%s" % (key, ICON_EXT[mime]) if mime else key + ".none")
    tmp = f + ".tmp"
    try:
        with open(tmp, "wb") as fh:
            fh.write(data)
        os.replace(tmp, f)
    except OSError:  # the icon is still served, it is just not remembered
        pass


def ic_build(key, apk, size):
    try:
        res = ic_compute(apk, size)
    except (ApiError, OSError) as e:  # root busy or file unreadable right now: do not remember the failure
        dbg("icon %s: %s" % (apk, getattr(e, "msg", e)))
        return None
    except Exception as e:  # noqa - not an APK, or a form this engine cannot read: remember "no icon"
        dbg("icon %s: %r" % (apk, e))
        res = None
    if res is None:
        ic_cache_put(key, b"", None)
        return None
    ic_cache_put(key, res[0], res[1])
    dbg("icon %s -> %s" % (apk, res[2]))
    return res


_ic_flight = {}  # cache key -> [lock, waiting requests]: one build per APK at a time
_ic_flight_lock = threading.Lock()


def ic_icon_of_apk(apk, m=None, b=None):
    """(data, mime, how) for an APK path; m and b (mtime, size) only make the cache key change when the file does."""
    key = hashlib.sha1(("%s|%s|%s|%s" % (ICON_VER, apk, m, b)).encode("utf-8", SE)).hexdigest()
    hit = ic_cache_get(key)
    if hit is None:
        with _ic_flight_lock:
            slot = _ic_flight.setdefault(key, [threading.Lock(), 0])
            slot[1] += 1
        try:
            with slot[0]:  # the same APK asked for twice at once: the second request waits and finds the finished icon
                hit = ic_cache_get(key)
                if hit is None:
                    with ICON_SEM:
                        return ic_build(key, apk, b)
        finally:
            with _ic_flight_lock:
                slot[1] -= 1
                if not slot[1]:
                    del _ic_flight[key]
    return (hit[0], hit[1], "cache") if hit else None


# -- installed apps and app folders --

PKG_RE = re.compile(r"^[A-Za-z][A-Za-z0-9_]*(\.[A-Za-z0-9_]+)+$")
PKG_DIRS = re.compile(r"^/(data/(data|user/\d+|user_de/\d+)|(sdcard|storage/emulated/\d+|data/media/\d+)/Android/(data|obb|media))$")
IC_PM_LINE = re.compile(r"^package:(/\S.*\.apk)=([\w.\-]+)\s*$")
_ic_pm = {"t": 0.0, "map": {}}
_ic_pm_lock = threading.Lock()
_ic_miss = {}  # package -> time of its last failed lookup


def ic_parse_pm(text):
    out = {}
    for line in text.splitlines():
        m = IC_PM_LINE.match(line.strip())  # the path may itself contain '=' (base64 folder names)
        if m:
            out[m.group(2)] = m.group(1)
    return out


def ic_installed(max_age=None):
    """{package: base APK path} of the installed apps (pm list). Refreshed when older than max_age seconds
    (default: two minutes, twenty seconds while the list is empty). Empty without root."""
    with _ic_pm_lock:
        limit = max_age if max_age is not None else (120 if _ic_pm["map"] else 20)
        if time.time() - _ic_pm["t"] > limit and have_root():
            found = {}
            for cmd in ("pm list packages -f", "cmd package list packages -f"):
                try:
                    found = ic_parse_pm(rsh_text(cmd, timeout=60)[1])
                except ApiError as e:
                    dbg("icon: %s failed: %s" % (cmd, e.msg))
                if found:
                    break
            _ic_pm.update(t=time.time(), map=found)
        return _ic_pm["map"]


def ic_installed_apk(pkg):
    """Base APK path of an installed package, or None."""
    if not PKG_RE.match(pkg):
        return None
    path = ic_installed().get(pkg)
    if path or not have_root() or time.time() - _ic_miss.get(pkg, 0) < 120:
        return path
    path = ic_installed(20).get(pkg)  # installed a moment ago: the list is refreshed at most every 20 s
    if not path:  # pm may be unusable here: look into the app folders directly
        try:
            out = rsh_text("ls -d /data/app/%(p)s-*/base.apk /data/app/*/%(p)s-*/base.apk 2>/dev/null" % {"p": pkg}, timeout=30)[1]
            path = next((x.strip() for x in out.splitlines() if x.strip().endswith("/base.apk")), None)
        except ApiError:
            path = None
    if not path:
        if len(_ic_miss) > 2000:
            _ic_miss.clear()
        _ic_miss[pkg] = time.time()
    return path


def ic_dir_target(path):
    """(apk_path, mtime, size) a folder stands for: the installed app of a package-named data folder, or the APK
    inside an app folder (/data/app/..., /system/app/...). (None, None, None) when it is no app folder."""
    name = base_of(path)
    if PKG_RE.match(name) and PKG_DIRS.match(parent_of(path)):
        return ic_installed_apk(name), None, None
    try:
        items = list_dir(path)
    except (ApiError, OSError):
        return None, None, None
    apks = [it for it in items if not it["d"] and it["n"].lower().endswith(".apk")]
    if not apks:
        return None, None, None
    apks.sort(key=lambda it: (it["n"] != "base.apk", it["n"] != name + ".apk",
                              it["n"].startswith(("split_", "config.")), it["n"]))
    return join_path(path, apks[0]["n"]), apks[0]["m"], apks[0]["b"]


def app_icon(path, is_dir=False, m=None, b=None):
    """(data, mime, how) of the icon that an app file (.apk .apks .xapk .xpk .apkm), an app folder or a package-named
    data folder stands for, or None. data is a PNG / WebP / JPEG as stored in the app, or an SVG drawn from its
    adaptive / vector icon. m and b are the file's mtime and size when the caller knows them (saves a stat)."""
    path = clean_path(path)
    try:
        if is_dir:
            apk, m, b = ic_dir_target(path)
        else:
            apk = path
            if not path.lower().endswith(APP_EXTS):
                return None
            if m is None or b is None:
                ent = follow_entry(entry_any(path))
                if ent is None or ent["d"]:
                    return None
                m, b = ent["m"], ent["b"]
    except ApiError as e:  # unreadable: no icon, not an error page
        dbg("icon %s: %s" % (path, e.msg))
        return None
    return ic_icon_of_apk(apk, m, b) if apk else None


# ===== 10. TOOLS: APK MANAGER, PHOTOS, AUDIO (Section 11) =====

# --- APK state and root install session ---

INSTALL_STAGE = "/data/local/tmp/rootinst"
INSTALLABLE = ("apk", "apks", "apkm", "xapk", "xpk")
DENSITY_BUCKETS = ((120, "ldpi"), (160, "mdpi"), (213, "tvdpi"), (240, "hdpi"), (320, "xhdpi"), (480, "xxhdpi"))
ABIS = {"arm64_v8a", "armeabi_v7a", "armeabi", "x86", "x86_64", "mips", "mips64"}
DPIS = {"ldpi", "mdpi", "hdpi", "xhdpi", "xxhdpi", "xxxhdpi", "tvdpi", "nodpi", "anydpi"}


def api_apk_state():
    need_root()
    rc, out, err = rsh_text("pm list packages -i --show-versioncode 2>/dev/null || pm list packages --show-versioncode",
                            timeout=60)
    if rc != 0:
        raise ApiError("Cannot read installed packages: %s" % trim_err(err or out))
    inst = {}
    for line in out.splitlines():
        m = re.match(r"^package:(\S+)", line)
        if not m:
            continue
        vc = re.search(r"versionCode:(\d+)", line)
        ins = re.search(r"installer=(\S+)", line)
        inst[m.group(1)] = {"version_name": "", "version_code": vc.group(1) if vc else "",
                            "installer": ins.group(1) if ins and ins.group(1) != "null" else ""}
    return {"ok": True, "installed": inst}


def device_profile():
    def prop(k):
        rc, out, _ = rsh_text("getprop %s" % k, timeout=10)
        return out.strip() if rc == 0 else ""

    abis = [a.replace("-", "_") for a in prop("ro.product.cpu.abilist").split(",") if a]
    dens = 0
    m = re.search(r"(\d+)", rsh_text("wm density", timeout=10)[1] or "")
    dens = int(m.group(1)) if m else int(prop("ro.sf.lcd_density") or 0)
    bucket = next((n for lim, n in DENSITY_BUCKETS if dens <= lim), "xxxhdpi") if dens else ""
    loc = (prop("persist.sys.locale") or prop("ro.product.locale") or "en-US").replace("-", "_")
    langs = {loc.split("_")[0].lower(), loc.lower(), "en"}
    return abis, bucket, langs


def choose_apks(names, base, all_splits, profile):
    """Base APK always; with 'All splits' also the splits that fit this device."""
    keep = [base]
    if not all_splits:
        return keep
    abis, bucket, langs = profile
    for n in names:
        if n == base:
            continue
        token = re.sub(r"^(split_)?config[._]", "", os.path.basename(n)[:-4]) if re.match(r"^(split_)?config[._]", os.path.basename(n)) else None
        if token is None:
            keep.append(n)  # feature split
        elif token in ABIS:
            if token in abis:
                keep.append(n)
        elif token in DPIS:
            if token in (bucket, "nodpi", "anydpi"):
                keep.append(n)
        elif re.match(r"^[a-z]{2,3}(_[a-zA-Z0-9]+)?$", token):
            if token.lower() in langs or token.split("_")[0].lower() in langs:
                keep.append(n)
        else:
            keep.append(n)
    return keep


def pm(cmd, timeout=600):
    rc, out, err = rsh_text("pm " + cmd, timeout=timeout)
    return rc, (out + err).strip()


def install_one(cx, job, path, opts, installed, profile):
    """Install one APK/bundle through a root `pm install-create` session. -> result dict."""
    name = base_of(path)
    res = {"path": path, "name": name, "ok": False, "message": ""}
    info = apk_info(path)
    pkg = info.get("package", "")
    ext = ext_of(path)
    tmpdir = tempfile.mkdtemp(prefix="fvapk_", dir=app_dir("tmp"))
    try:
        files, obbs = [], []
        with LocalCopy(path) as local:
            if ext == "apk":
                files.append((local, "base.apk"))
            else:
                zf = zipfile.ZipFile(local)
                try:
                    names = [n for n in zf.namelist() if n.lower().endswith(".apk")]
                    base = bundle_base_apk(zf, pkg)
                    if not base:
                        raise ApiError("No APK found inside %s" % name)
                    for i, n in enumerate(choose_apks(names, base, opts["all"], profile)):
                        out = os.path.join(tmpdir, "%d_%s" % (i, os.path.basename(n)))
                        with open(out, "wb") as f:
                            f.write(zf.read(n))
                        files.append((out, "base.apk" if n == base else os.path.basename(n)))
                    if ext == "xapk" and "manifest.json" in zf.namelist():
                        for ex in json.loads(zf.read("manifest.json").decode("utf-8", "replace")).get("expansions", []):
                            src = ex.get("file")
                            if src in zf.namelist():
                                out = os.path.join(tmpdir, "obb_" + os.path.basename(src))
                                with open(out, "wb") as f:
                                    f.write(zf.read(src))
                                obbs.append((out, ex.get("install_path") or "Android/obb/%s/%s" % (pkg, os.path.basename(src))))
                finally:
                    zf.close()
            job.check()
            rsh_ok("rm -rf %s; mkdir -p %s; chmod 777 %s" % ((q(INSTALL_STAGE),) * 3), "Cannot prepare the staging folder")
            staged = []
            for i, (src, nm) in enumerate(files):
                dst = "%s/%d_%s" % (INSTALL_STAGE, i, nm)
                rsh_ok("cp -f -- %s %s && chmod 644 %s" % (q(src), q(dst), q(dst)), "Cannot stage %s" % nm, timeout=600)
                staged.append((dst, nm, os.path.getsize(src)))
            user = {"0": "--user 0", "all": "--user all", "current": "--user current"}.get(opts["user"], "")
            if opts["unin"] and pkg and pkg in installed:
                rc, msg = pm("uninstall %s %s" % (user, q(pkg)))
                job.say("%s: uninstall -> %s" % (name, msg))
                installed.pop(pkg, None)
            flags = ["-i", q(opts["inst"]), "-S", str(sum(s for _, _, s in staged))]
            if pkg and pkg in installed:
                flags.append("-r")
            if opts["grant"]:
                flags.append("-g")
            if user:
                flags.append(user)
            rc, msg = pm("install-create " + " ".join(flags))
            m = re.search(r"\[(\d+)\]", msg)
            if rc != 0 or not m:
                res["message"] = msg or "install-create failed"
                return res
            sid = m.group(1)
            for dst, nm, size in staged:
                job.check()
                rc, msg = pm("install-write -S %d %s %s %s" % (size, sid, q(nm), q(dst)))
                if "Success" not in msg:
                    pm("install-abandon " + sid)
                    res["message"] = msg or "install-write failed"
                    return res
            rc, msg = pm("install-commit " + sid)
            res["ok"] = "Success" in msg
            if not res["ok"]:
                pm("install-abandon " + sid)
            res["message"] = msg or ("Success" if res["ok"] else "install-commit failed")
            if res["ok"]:
                for src, rel in obbs:
                    dst = "/sdcard/" + rel.lstrip("/")
                    rsh_ok(SH_FUNCS + "mkdir -p %s && cp -f -- %s %s && own /sdcard/Android/obb %s" % (
                        q(parent_of(dst)), q(src), q(dst), q(parent_of(dst))), "Cannot copy OBB", timeout=900)
                    res["message"] += " (OBB copied)"
                if pkg:
                    installed[pkg] = {"installer": opts["inst"]}
            return res
    finally:
        shutil.rmtree(tmpdir, ignore_errors=True)


def apk_install_job(cx, job, paths, opts):
    need_root()
    st = api_apk_state()["installed"]
    profile = device_profile() if opts["all"] else ([], "", set())
    results = []
    try:
        for i, p in enumerate(paths):
            job.check()
            job.set(msg="Installing %s (%d/%d)" % (base_of(p), i + 1, len(paths)), pct=i * 100.0 / len(paths))
            try:
                r = install_one(cx, job, p, opts, st, profile)
            except ApiError as e:
                r = {"path": p, "name": base_of(p), "ok": False, "message": e.msg}
            job.say("%s: %s" % (r["name"], r["message"]))
            results.append(r)
    finally:
        rsh("rm -rf %s" % q(INSTALL_STAGE), timeout=30)
    okn = sum(1 for r in results if r["ok"])
    return {"ok": True, "items": results, "done": okn, "failed": [{"path": r["path"], "error": r["message"]} for r in results if not r["ok"]]}


# --- photos ---

PHOTO_DIRS = ("drPhoto_Output", "drPhoto_Stitched", "drPhoto_OCR", "drPhoto_SplitGroup")


def resample():
    Image = get_pillow()[0]
    return Image.Resampling.LANCZOS if hasattr(Image, "Resampling") else Image.LANCZOS


def load_image(path):
    """Decoded, EXIF-rotated PIL image from any readable/root-only path."""
    Image, ImageOps = need_pillow()
    ent = entry_any(path)
    if ent is None:
        raise ApiError("Not found: %s" % path, 404)
    if ent["b"] > 128 * 1024 * 1024:
        raise ApiError("%s is too large to process" % base_of(path))
    try:
        img = Image.open(io.BytesIO(b"".join(file_chunks(path))))
        img.load()
        return ImageOps.exif_transpose(img)
    except ApiError:
        raise
    except Exception as e:  # noqa - Pillow raises many types for broken files
        raise ApiError("Cannot read image %s: %s" % (base_of(path), e))


def rgb(img, bg=(255, 255, 255)):
    Image = get_pillow()[0]
    if img.mode in ("RGBA", "LA") or (img.mode == "P" and "transparency" in img.info):
        img = img.convert("RGBA")
        canvas = Image.new("RGB", img.size, bg)
        canvas.paste(img, mask=img.split()[-1])
        return canvas
    return img.convert("RGB")


def stitch_canvas(imgs, layout):
    Image = get_pillow()[0]
    imgs = [rgb(i) for i in imgs]
    mw, mh = max(i.width for i in imgs), max(i.height for i in imgs)
    if layout == 0:
        canvas = Image.new("RGB", (sum(i.width for i in imgs), mh), "white")
        x = 0
        for i in imgs:
            canvas.paste(i, (x, (mh - i.height) // 2))
            x += i.width
    elif layout == 1:
        canvas = Image.new("RGB", (mw, sum(i.height for i in imgs)), "white")
        y = 0
        for i in imgs:
            canvas.paste(i, ((mw - i.width) // 2, y))
            y += i.height
    else:
        cols = int(-(-len(imgs) ** 0.5 // 1))
        rows = -(-len(imgs) // cols)
        canvas = Image.new("RGB", (cols * mw, rows * mh), "white")
        for k, i in enumerate(imgs):
            canvas.paste(i, ((k % cols) * mw + (mw - i.width) // 2, (k // cols) * mh + (mh - i.height) // 2))
    return canvas


PPT_NS = ('xmlns:a="http://schemas.openxmlformats.org/drawingml/2006/main" '
          'xmlns:r="http://schemas.openxmlformats.org/officeDocument/2006/relationships" '
          'xmlns:p="http://schemas.openxmlformats.org/presentationml/2006/main"')
PPT_GRP = ('<p:nvGrpSpPr><p:cNvPr id="1" name=""/><p:cNvGrpSpPr/><p:nvPr/></p:nvGrpSpPr><p:grpSpPr><a:xfrm><a:off x="0" y="0"/>'
           '<a:ext cx="0" cy="0"/><a:chOff x="0" y="0"/><a:chExt cx="0" cy="0"/></a:xfrm></p:grpSpPr>')
RELS = "http://schemas.openxmlformats.org/officeDocument/2006/relationships"
PPT_THEME = (
    '<?xml version="1.0" encoding="UTF-8" standalone="yes"?><a:theme xmlns:a="http://schemas.openxmlformats.org/drawingml/2006/main" name="FileVault">'
    '<a:themeElements><a:clrScheme name="FV"><a:dk1><a:sysClr val="windowText" lastClr="000000"/></a:dk1><a:lt1><a:sysClr val="window" lastClr="FFFFFF"/></a:lt1>'
    '<a:dk2><a:srgbClr val="1F2937"/></a:dk2><a:lt2><a:srgbClr val="F3F4F6"/></a:lt2><a:accent1><a:srgbClr val="3FB950"/></a:accent1><a:accent2><a:srgbClr val="58A6FF"/></a:accent2>'
    '<a:accent3><a:srgbClr val="BC8CFF"/></a:accent3><a:accent4><a:srgbClr val="F0883E"/></a:accent4><a:accent5><a:srgbClr val="F778BA"/></a:accent5><a:accent6><a:srgbClr val="E3B341"/></a:accent6>'
    '<a:hlink><a:srgbClr val="0563C1"/></a:hlink><a:folHlink><a:srgbClr val="954F72"/></a:folHlink></a:clrScheme>'
    '<a:fontScheme name="FV"><a:majorFont><a:latin typeface="Calibri"/><a:ea typeface=""/><a:cs typeface=""/></a:majorFont><a:minorFont><a:latin typeface="Calibri"/><a:ea typeface=""/><a:cs typeface=""/></a:minorFont></a:fontScheme>'
    '<a:fmtScheme name="FV"><a:fillStyleLst><a:solidFill><a:schemeClr val="phClr"/></a:solidFill><a:solidFill><a:schemeClr val="phClr"/></a:solidFill><a:solidFill><a:schemeClr val="phClr"/></a:solidFill></a:fillStyleLst>'
    '<a:lnStyleLst><a:ln w="6350"><a:solidFill><a:schemeClr val="phClr"/></a:solidFill></a:ln><a:ln w="12700"><a:solidFill><a:schemeClr val="phClr"/></a:solidFill></a:ln><a:ln w="19050"><a:solidFill><a:schemeClr val="phClr"/></a:solidFill></a:ln></a:lnStyleLst>'
    '<a:effectStyleLst><a:effectStyle><a:effectLst/></a:effectStyle><a:effectStyle><a:effectLst/></a:effectStyle><a:effectStyle><a:effectLst/></a:effectStyle></a:effectStyleLst>'
    '<a:bgFillStyleLst><a:solidFill><a:schemeClr val="phClr"/></a:solidFill><a:solidFill><a:schemeClr val="phClr"/></a:solidFill><a:solidFill><a:schemeClr val="phClr"/></a:solidFill></a:bgFillStyleLst></a:fmtScheme>'
    '</a:themeElements></a:theme>')


def build_pptx(path, jpegs):
    """Minimal valid OOXML deck: one slide per image, picture fitted and centered."""
    W, H = 12192000, 6858000
    hdr = '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
    n = len(jpegs)
    with zipfile.ZipFile(path, "w", zipfile.ZIP_DEFLATED) as z:
        ct = ('<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">'
              '<Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/>'
              '<Default Extension="xml" ContentType="application/xml"/><Default Extension="jpg" ContentType="image/jpeg"/>'
              '<Override PartName="/ppt/presentation.xml" ContentType="application/vnd.openxmlformats-officedocument.presentationml.presentation.main+xml"/>'
              '<Override PartName="/ppt/slideMasters/slideMaster1.xml" ContentType="application/vnd.openxmlformats-officedocument.presentationml.slideMaster+xml"/>'
              '<Override PartName="/ppt/slideLayouts/slideLayout1.xml" ContentType="application/vnd.openxmlformats-officedocument.presentationml.slideLayout+xml"/>'
              '<Override PartName="/ppt/theme/theme1.xml" ContentType="application/vnd.openxmlformats-officedocument.theme+xml"/>'
              + "".join('<Override PartName="/ppt/slides/slide%d.xml" ContentType="application/vnd.openxmlformats-officedocument.presentationml.slide+xml"/>' % (i + 1) for i in range(n))
              + "</Types>")
        z.writestr("[Content_Types].xml", hdr + ct)
        z.writestr("_rels/.rels", hdr + '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
                   '<Relationship Id="rId1" Type="%s/officeDocument" Target="ppt/presentation.xml"/></Relationships>' % RELS)
        z.writestr("ppt/presentation.xml", hdr + '<p:presentation %s><p:sldMasterIdLst><p:sldMasterId id="2147483648" r:id="rId1"/></p:sldMasterIdLst>'
                   '<p:sldIdLst>%s</p:sldIdLst><p:sldSz cx="%d" cy="%d"/><p:notesSz cx="6858000" cy="9144000"/></p:presentation>'
                   % (PPT_NS, "".join('<p:sldId id="%d" r:id="rId%d"/>' % (256 + i, i + 3) for i in range(n)), W, H))
        z.writestr("ppt/_rels/presentation.xml.rels", hdr + '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
                   '<Relationship Id="rId1" Type="%s/slideMaster" Target="slideMasters/slideMaster1.xml"/>'
                   '<Relationship Id="rId2" Type="%s/theme" Target="theme/theme1.xml"/>%s</Relationships>'
                   % (RELS, RELS, "".join('<Relationship Id="rId%d" Type="%s/slide" Target="slides/slide%d.xml"/>' % (i + 3, RELS, i + 1) for i in range(n))))
        z.writestr("ppt/slideMasters/slideMaster1.xml", hdr + '<p:sldMaster %s><p:cSld><p:spTree>%s</p:spTree></p:cSld>'
                   '<p:clrMap bg1="lt1" tx1="dk1" bg2="lt2" tx2="dk2" accent1="accent1" accent2="accent2" accent3="accent3" accent4="accent4" accent5="accent5" accent6="accent6" hlink="hlink" folHlink="folHlink"/>'
                   '<p:sldLayoutIdLst><p:sldLayoutId id="2147483649" r:id="rId1"/></p:sldLayoutIdLst></p:sldMaster>' % (PPT_NS, PPT_GRP))
        z.writestr("ppt/slideMasters/_rels/slideMaster1.xml.rels", hdr + '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
                   '<Relationship Id="rId1" Type="%s/slideLayout" Target="../slideLayouts/slideLayout1.xml"/>'
                   '<Relationship Id="rId2" Type="%s/theme" Target="../theme/theme1.xml"/></Relationships>' % (RELS, RELS))
        z.writestr("ppt/slideLayouts/slideLayout1.xml", hdr + '<p:sldLayout %s type="blank" preserve="1"><p:cSld name="Blank"><p:spTree>%s</p:spTree></p:cSld>'
                   '<p:clrMapOvr><a:masterClrMapping/></p:clrMapOvr></p:sldLayout>' % (PPT_NS, PPT_GRP))
        z.writestr("ppt/slideLayouts/_rels/slideLayout1.xml.rels", hdr + '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
                   '<Relationship Id="rId1" Type="%s/slideMaster" Target="../slideMasters/slideMaster1.xml"/></Relationships>' % RELS)
        z.writestr("ppt/theme/theme1.xml", PPT_THEME)
        for i, (data, w, h) in enumerate(jpegs):
            k = i + 1
            s = min(W / w, H / h)
            cw, ch = int(w * s), int(h * s)
            z.writestr("ppt/media/image%d.jpg" % k, data)
            z.writestr("ppt/slides/slide%d.xml" % k, hdr + '<p:sld %s><p:cSld><p:spTree>%s<p:pic><p:nvPicPr><p:cNvPr id="2" name="Picture %d"/>'
                       '<p:cNvPicPr><a:picLocks noChangeAspect="1"/></p:cNvPicPr><p:nvPr/></p:nvPicPr><p:blipFill><a:blip r:embed="rId2"/><a:stretch><a:fillRect/></a:stretch></p:blipFill>'
                       '<p:spPr><a:xfrm><a:off x="%d" y="%d"/><a:ext cx="%d" cy="%d"/></a:xfrm><a:prstGeom prst="rect"><a:avLst/></a:prstGeom></p:spPr></p:pic></p:spTree></p:cSld>'
                       '<p:clrMapOvr><a:masterClrMapping/></p:clrMapOvr></p:sld>' % (PPT_NS, PPT_GRP, k, (W - cw) // 2, (H - ch) // 2, cw, ch))
            z.writestr("ppt/slides/_rels/slide%d.xml.rels" % k, hdr + '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
                       '<Relationship Id="rId1" Type="%s/slideLayout" Target="../slideLayouts/slideLayout1.xml"/>'
                       '<Relationship Id="rId2" Type="%s/image" Target="../media/image%d.jpg"/></Relationships>' % (RELS, RELS, k))


def jpeg_bytes(img, quality=90):
    buf = io.BytesIO()
    rgb(img).save(buf, "JPEG", quality=quality)
    return buf.getvalue()


def ordered_images(paths, by_date):
    ents = []
    for p in paths:
        e = entry_any(clean_path(p))
        if e and not e["d"]:
            ents.append(e)
    ents.sort(key=(lambda e: (e["m"], natural_key(e["n"]))) if by_date else (lambda e: natural_key(e["n"])))
    return ents


def tmp_file(suffix=""):
    return os.path.join(app_dir("tmp"), "t_%s%s" % (secrets.token_hex(6), suffix))


def photo_resize(cx, job, ents, folder, o):
    w, h = int(o.get("w") or 0), int(o.get("h") or 0)
    if w <= 0 or h <= 0:
        raise ApiError("Enter a width and height in pixels")
    rm, pc = int(o.get("rm") or 0), int(o.get("pc") or 0)
    bg = (255, 255, 255) if pc == 0 else (0, 0, 0) if pc == 1 else tuple(int((o.get("hex") or "#ffffff").lstrip("#")[i:i + 2] or "ff", 16) for i in (0, 2, 4))
    ImageOps = get_pillow()[1]
    for i, e in enumerate(ents):
        job.check()
        job.set(msg="Resizing %s (%d/%d)" % (e["n"], i + 1, len(ents)), done=i, total=len(ents))
        img = load_image(e["path"])
        out = ImageOps.fit(rgb(img), (w, h), method=resample()) if rm == 0 else (
            ImageOps.pad(rgb(img), (w, h), method=resample(), color=bg) if rm == 1 else rgb(img).resize((w, h), resample()))
        stem, ext = os.path.splitext(e["n"])
        name = "resized_" + (e["n"] if ext.lower() in (".jpg", ".jpeg") else stem + ".jpg")
        t = tmp_file(".jpg")
        try:
            out.save(t, "JPEG", quality=95)
            emit_local_file(cx, folder, name, t)
        finally:
            if os.path.exists(t):
                os.remove(t)
    return len(ents)


def photo_stitch(cx, job, ents, folder, o):
    Image = get_pillow()[0]
    lay, fmt, per = int(o.get("lay") or 0), int(o.get("fmt") or 0), int(o.get("per") or 0)
    spd = 1000 if int(o.get("spd") or 0) == 0 else 300
    ext = ("jpg", "png", "pdf", "pptx", "html", "gif", "mp4")[fmt]
    anim = fmt >= 5
    if fmt == 6:
        need_tool("ffmpeg")
    groups = [ents] if (anim or per <= 0) else [ents[i:i + per] for i in range(0, len(ents), per)]
    made = 0
    for gi, grp in enumerate(groups):
        job.check()
        job.set(msg="Stitching %d/%d" % (gi + 1, len(groups)), done=gi, total=len(groups))
        imgs = [load_image(e["path"]) for e in grp]
        name = ("stitched_animation.%s" % ext) if anim else ("stitched_%d.%s" % (gi + 1, ext) if len(groups) > 1 else "stitched_all.%s" % ext)
        t = tmp_file("." + ext)
        try:
            if fmt in (0, 1):
                canvas = stitch_canvas(imgs, lay)
                canvas.save(t, "JPEG", quality=92) if fmt == 0 else canvas.save(t, "PNG")
            elif fmt == 2:
                pages = [rgb(i) for i in imgs]
                pages[0].save(t, "PDF", save_all=True, append_images=pages[1:], resolution=100.0)
            elif fmt == 3:
                build_pptx(t, [(jpeg_bytes(i), i.width, i.height) for i in imgs])
            elif fmt == 4:
                body = "".join('<figure><img src="data:image/jpeg;base64,%s" alt="%s"><figcaption>%s</figcaption></figure>' % (
                    base64.b64encode(jpeg_bytes(i, 85)).decode("ascii"), e["n"].replace('"', "&quot;"), e["n"].replace("<", "&lt;"))
                    for i, e in zip(imgs, grp))
                with open(t, "w", encoding="utf-8") as f:
                    f.write('<!DOCTYPE html><html><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">'
                            '<title>Stitched images</title><style>body{margin:0;background:#111;color:#ddd;font-family:sans-serif}'
                            'figure{margin:0 auto 12px;max-width:100%%;text-align:center}img{max-width:100%%;height:auto}</style></head><body>%s</body></html>' % body)
            else:
                mw, mh = max(i.width for i in imgs), max(i.height for i in imgs)
                frames = []
                for i in imgs:
                    c = Image.new("RGB", (mw - mw % 2, mh - mh % 2), "white")
                    r = rgb(i)
                    r.thumbnail(c.size)
                    c.paste(r, ((c.width - r.width) // 2, (c.height - r.height) // 2))
                    frames.append(c)
                if fmt == 5:
                    frames[0].save(t, "GIF", save_all=True, append_images=frames[1:], duration=spd, loop=0)
                else:
                    fd = tempfile.mkdtemp(prefix="fvfr_", dir=app_dir("tmp"))
                    try:
                        for k, fr in enumerate(frames):
                            fr.save(os.path.join(fd, "f_%05d.jpg" % k), "JPEG", quality=92)
                        run_ffmpeg(job, ["-framerate", "%.4f" % (1000.0 / spd), "-i", os.path.join(fd, "f_%05d.jpg"),
                                         "-c:v", "libx264", "-pix_fmt", "yuv420p", t], "stitch")
                    finally:
                        shutil.rmtree(fd, ignore_errors=True)
            emit_local_file(cx, folder, name, t)
            made += 1
        finally:
            if os.path.exists(t):
                os.remove(t)
    return made


def tesseract_langs():
    out = subprocess.run([which_any("tesseract"), "--list-langs"], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, timeout=30).stdout.decode("utf-8", SE)
    return set(out.split())


def photo_ocr(cx, job, ents, folder, o):
    need_tool("tesseract")
    ImageOps = need_pillow()[1]
    missing = {"ara", "eng"} - tesseract_langs()
    if missing:
        raise ApiError("tesseract language data missing: %s. Install it (pkg install tesseract and the Arabic/English data)." % ", ".join(sorted(missing)), 501)
    merged = int(o.get("ocr") or 0) == 0
    parts = []
    for i, e in enumerate(ents):
        job.check()
        job.set(msg="OCR %s (%d/%d)" % (e["n"], i + 1, len(ents)), done=i, total=len(ents))
        img = ImageOps.autocontrast(load_image(e["path"]).convert("L"))
        src, base = tmp_file(".png"), tmp_file("")
        try:
            img.save(src, "PNG")
            p = spawn([which_any("tesseract"), src, base, "-l", "ara+eng"], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
            job.procs.append(p)
            _, err = p.communicate()
            reap(p)
            job.procs.remove(p)
            job.check()
            if p.returncode != 0:
                raise ApiError("tesseract failed on %s: %s" % (e["n"], trim_err(err)))
            with open(base + ".txt", encoding="utf-8", errors="replace") as f:
                text = f.read()
        finally:
            for x in (src, base + ".txt"):
                if os.path.exists(x):
                    os.remove(x)
        if merged:
            parts.append("--- %s ---\n%s\n" % (e["n"], text.strip()))
        else:
            t = tmp_file(".txt")
            try:
                with open(t, "w", encoding="utf-8") as f:
                    f.write(text)
                emit_local_file(cx, folder, os.path.splitext(e["n"])[0] + ".txt", t)
            finally:
                os.remove(t)
    if merged:
        t = tmp_file(".txt")
        try:
            with open(t, "w", encoding="utf-8") as f:
                f.write("\n".join(parts))
            emit_local_file(cx, folder, "merged_ocr.txt", t)
        finally:
            os.remove(t)
    return len(ents)


def photo_split(cx, job, ents, folder, o):
    rev = int(o.get("spl") or 0) == 1
    made = 0
    for i, e in enumerate(ents):
        job.check()
        job.set(msg="Splitting %s (%d/%d)" % (e["n"], i + 1, len(ents)), done=i, total=len(ents))
        img = load_image(e["path"])
        W, H = img.size
        if W == H:
            job.say("Skipped %s (square)" % e["n"])
            continue
        if H > W:
            first, second = img.crop((0, 0, W, H // 2)), img.crop((0, H // 2, W, H))
        else:
            first, second = img.crop((W // 2, 0, W, H)), img.crop((0, 0, W // 2, H))
        if rev:
            first, second = second, first
        stem, ext = os.path.splitext(e["n"])
        sub = create_node(cx, folder, stem, True)["path"] if not path_exists_any(join_path(folder, stem)) else join_path(folder, stem)
        for k, part in enumerate((first, second), 1):
            t = tmp_file(ext or ".jpg")
            try:
                fmt = {".png": "PNG", ".gif": "GIF", ".webp": "WEBP", ".bmp": "BMP"}.get(ext.lower(), "JPEG")
                (part.convert("RGB") if fmt == "JPEG" else part).save(t, fmt)
                emit_local_file(cx, sub, "%d%s" % (k, ext), t)
            finally:
                if os.path.exists(t):
                    os.remove(t)
        made += 1
    return made


def path_exists_any(p):
    return entry_any(p) is not None


def api_photos(cx, sid, o):
    need_pillow()
    act = int(o.get("act") or 0)
    if act not in (0, 1, 2, 3):
        raise ApiError("Unknown photo action")
    d = clean_path(o.get("dir") or "/sdcard")
    ents = ordered_images(o.get("paths") or [], int(o.get("ord") or 0) == 1)
    if not ents:
        raise ApiError("No images found in this scope")
    if act == 0 and not (int(o.get("w") or 0) > 0 and int(o.get("h") or 0) > 0):
        raise ApiError("Enter a width and height in pixels")
    if act == 2:
        need_tool("tesseract")

    def run(job):
        cx.job = job
        ensure_writable(cx, d)
        folder = create_node(cx, d, free_name_any(d, PHOTO_DIRS[act], True), True)["path"]
        n = (photo_resize, photo_stitch, photo_ocr, photo_split)[act](cx, job, ents, folder, o)
        return {"ok": True, "done": n, "folder": folder, "name": base_of(folder), "notes": cx.notes, "failed": []}

    return {"ok": True, "job": Jobs.start("photos", sid, run).id}


# --- audio, video and image conversion ---

EQ_FREQS = [20, 25, 31.5, 40, 50, 63, 80, 100, 125, 160, 200, 250, 315, 400, 500, 630, 800, 1000, 1300, 1600, 2000, 2500,
            3200, 4000, 5000, 6300, 8000, 10000, 12500, 16000, 20000]
EQ_HIGH = [-15, -15, -15, -15, -15, -15, -15, -15, -15, -15, -15, -7.5, -3.6, 1, 0.5, 0.5, 4, 5.9, 7.4, 8.2, 8.3, 8.8, 9.3,
           8.8, 7.9, 8.4, 7.7, 6.8, 6, 7.2, 8.2]
EQ_LOW = [-15, -13.9, -12.5, -11.2, -10.6, -9.9, -9.3, -8.5, -7.7, -6.8, -6.2, -5.5, -4.2, -2.7, -5.8, -11.3, -9.6, -7.7,
          -9.8, -8.8, -10.4, -6.9, -3.6, -0.3, 0.7, 1.5, 0.4, -0.7, -1.5, -2.6, -5.3]
AUDIO_FORMATS = ("MP3", "AAC", "M4A", "OPUS", "OGG", "WAV", "FLAC")
MUXERS = {"mp3": "mp3", "aac": "adts", "m4a": "ipod", "opus": "ogg", "ogg": "ogg", "wav": "wav", "flac": "flac"}
HMS = re.compile(r"^\d{1,2}(:\d{2}){0,2}(\.\d+)?$")


def eq_filter(kind):
    gains = {1: EQ_HIGH, 2: EQ_LOW}.get(kind)
    if not gains:
        return ""
    return ",".join("equalizer=f=%s:t=o:w=0.33:g=%s" % (f, g) for f, g in zip(EQ_FREQS, gains) if g)


def audio_plan(o):
    """Options -> (extension, encoder name, ffmpeg codec args) following the spec table."""
    fmt = str(o.get("fmt") or "MP3").upper()
    if fmt not in AUDIO_FORMATS:
        raise ApiError("Unknown audio format %s" % fmt)
    mode = str(o.get("mode") or "CBR").upper()
    kb = int(o.get("br") or 192)
    vq = {"low": 0, "mid": 1, "high": 2}.get(str(o.get("vq") or "mid").lower(), 1)
    dep = str(o.get("dep") or "auto").lower()
    fdk = "libfdk_aac" in api_caps()["encoders"]
    if fmt == "MP3":
        a = ["-c:a", "libmp3lame"] + (["-b:a", "%dk" % kb] if mode == "CBR" else ["-abr", "1", "-b:a", "%dk" % kb] if mode == "ABR" else ["-q:a", str((6, 2, 0)[vq])])
        return "mp3", "libmp3lame", a
    if fmt in ("AAC", "M4A"):
        if mode == "VBR":
            a = ["-c:a", "libfdk_aac", "-vbr", str((2, 4, 5)[vq])] if fdk else ["-c:a", "aac", "-q:a", str((0.8, 1.4, 2.0)[vq])]
        else:
            a = ["-c:a", "aac", "-b:a", "%dk" % kb]
        if fmt == "M4A":
            a += ["-movflags", "+faststart"]
        return fmt.lower(), "libfdk_aac" if (mode == "VBR" and fdk) else "aac", a
    if fmt == "OPUS":
        t = (110, 190, 250)[vq] if mode == "VBR" else kb
        vb = {"CBR": "off", "ABR": "constrained", "VBR": "on"}[mode if mode in ("CBR", "ABR", "VBR") else "CBR"]
        return "opus", "libopus", ["-c:a", "libopus", "-vbr", vb, "-b:a", "%dk" % t]
    if fmt == "OGG":
        return "ogg", "libvorbis", ["-c:a", "libvorbis"] + (["-q:a", str((3, 6, 8)[vq])] if mode == "VBR" else ["-b:a", "%dk" % kb])
    if fmt == "WAV":
        c = {"16": "pcm_s16le", "24": "pcm_s24le", "32": "pcm_s32le"}.get(dep, "pcm_s16le")
        return "wav", c, ["-c:a", c]
    a = ["-c:a", "flac"]
    if dep == "16":
        a += ["-sample_fmt", "s16"]
    elif dep in ("24", "32"):
        a += ["-sample_fmt", "s32"] + (["-bits_per_raw_sample", "24"] if dep == "24" else [])
    return "flac", "flac", a


def probe_duration(path):
    ffp = which_any("ffprobe")
    if ffp:
        try:
            out = subprocess.run([ffp, "-v", "error", "-show_entries", "format=duration", "-of", "csv=p=0", path],
                                 stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=30).stdout.decode()
            return float(out.strip().splitlines()[0])
        except (OSError, subprocess.SubprocessError, ValueError, IndexError):
            pass
    try:
        err = subprocess.run([which_any("ffmpeg"), "-hide_banner", "-i", path], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                             stderr=subprocess.PIPE, timeout=30).stderr.decode("utf-8", SE)
        m = re.search(r"Duration:\s*(\d+):(\d+):(\d+\.?\d*)", err)
        return int(m.group(1)) * 3600 + int(m.group(2)) * 60 + float(m.group(3)) if m else 0.0
    except (OSError, subprocess.SubprocessError):
        return 0.0


def run_ffmpeg(job, args, label, duration=0.0, on_frac=None):
    """Run ffmpeg with real progress (-progress pipe:1). Returns normally on success, raises ApiError otherwise."""
    ff = which_any("ffmpeg")
    if not ff:
        raise ApiError(HINTS["ffmpeg"], 501)
    p = spawn([ff, "-hide_banner", "-nostdin", "-loglevel", "error", "-progress", "pipe:1", "-nostats"] + args)
    job.procs.append(p)
    tail = collections.deque(maxlen=12)

    def drain():
        for line in p.stderr:
            tail.append(line.decode("utf-8", SE).rstrip())

    t = threading.Thread(target=drain, daemon=True)
    t.start()
    try:
        for raw in p.stdout:
            line = raw.decode("utf-8", SE).strip()
            m = re.match(r"out_time_(?:us|ms)=(\d+)", line)
            if m and duration > 0 and on_frac:
                on_frac(min(1.0, int(m.group(1)) / 1e6 / duration))
            if job.cancel.is_set():
                kill_proc(p)
                break
        p.wait()
        t.join(2)
    finally:
        reap(p)
        if p in job.procs:
            job.procs.remove(p)
    job.check()
    for l in tail:
        if l:
            job.say("%s: %s" % (label, l))
    if p.returncode != 0:
        raise ApiError("ffmpeg failed (%s): %s" % (label, trim_err("\n".join(tail))))


def convert_files(cx, job, ents, build_args, out_ext, label):
    """Shared loop for audio/video conversion: ffmpeg per file, output next to the source."""
    need_tool("ffmpeg")
    done, failed = 0, []
    for i, e in enumerate(ents):
        job.check()
        job.set(msg="%s %s (%d/%d)" % (label, e["n"], i + 1, len(ents)), pct=i * 100.0 / len(ents))
        tmp = tmp_file("." + out_ext)
        try:
            with LocalCopy(e["path"]) as src:
                dur = probe_duration(src)
                args, muxer = build_args(src, tmp)
                run_ffmpeg(job, args + ["-f", muxer, tmp] if muxer else args + [tmp], e["n"], dur,
                           lambda fr, i=i: job.set(pct=(i + fr) * 100.0 / len(ents)))
            stem = os.path.splitext(e["n"])[0]
            final = emit_local_file(cx, parent_of(e["path"]), "%s.%s" % (stem, out_ext), tmp)
            done += 1
            job.say("%s -> %s" % (e["n"], base_of(final)))
        except Cancelled:
            raise
        except ApiError as ex:
            failed.append({"path": e["path"], "error": ex.msg})
            job.say("FAILED %s: %s" % (e["n"], ex.msg))
        finally:
            if os.path.exists(tmp):
                os.remove(tmp)
    return done, failed


def api_audio(cx, sid, o):
    need_tool("ffmpeg")
    ext, enc, codec = audio_plan(o)
    need_encoder(enc)
    ents = [e for e in (entry_any(clean_path(p)) for p in o.get("paths") or []) if e and not e["d"]]
    if not ents:
        raise ApiError("No audio files here")
    sr, ch = int(o.get("sr") or 0), int(o.get("ch") or 0)
    ts, te = (o.get("ts") or "").strip(), (o.get("te") or "").strip()
    for v in (ts, te):
        if v and not HMS.match(v):
            raise ApiError("Trim times use HH:MM:SS (for example 00:01:30)")
    eq = eq_filter(int(o.get("eq") or 0))

    def build(src, tmp):
        a = ["-i", src, "-vn", "-map_metadata", "0"] + codec
        if sr:
            a += ["-ar", str(sr)]
        if ch in (1, 2):
            a += ["-ac", str(ch)]
        if ts:
            a += ["-ss", ts]
        if te:
            a += ["-to", te]
        if eq:
            a += ["-af", eq]
        return a, MUXERS[ext]

    def run(job):
        cx.job = job
        done, failed = convert_files(cx, job, ents, build, ext, "Converting")
        return {"ok": True, "done": done, "failed": failed, "notes": cx.notes}

    return {"ok": True, "job": Jobs.start("audio", sid, run).id}


CONV_AUDIO = {"MP3": ("mp3", "libmp3lame", "mp3"), "AAC": ("aac", "aac", "adts"), "OGG": ("ogg", "libvorbis", "ogg"),
              "FLAC": ("flac", "flac", "flac"), "WAV": ("wav", "pcm_s16le", "wav"), "OPUS": ("opus", "libopus", "ogg")}
CONV_VIDEO = {"MP4": ("mp4", "libx264", "aac", "mp4"), "MKV": ("mkv", "libx264", "aac", "matroska"),
              "WEBM": ("webm", "libvpx-vp9", "libopus", "webm"), "AVI": ("avi", "mpeg4", "libmp3lame", "avi")}
CRF = {"libx264": (20, 24, 28), "libvpx-vp9": (28, 33, 38), "mpeg4": (3, 6, 10)}


def api_convert(cx, sid, o):
    kind = o.get("kind")
    vals = [str(v) for v in (o.get("opts") or [])]
    keep = bool(o.get("keep", True))
    ents = [e for e in (entry_any(clean_path(p)) for p in o.get("paths") or []) if e and not e["d"]]
    if not ents:
        raise ApiError("Nothing to convert")
    if kind in ("audio", "video"):
        need_tool("ffmpeg")
    if kind == "audio":
        ext, enc, muxer = CONV_AUDIO.get(vals[0] if vals else "MP3", CONV_AUDIO["MP3"])
        need_encoder(enc)
        kbps = (vals[1] if len(vals) > 1 else "192k").rstrip("k")
        sr = 44100 if (vals[2] if len(vals) > 2 else "").startswith("44") else 48000
        ch = 1 if (vals[3] if len(vals) > 3 else "") == "Mono" else 2

        def build(src, tmp):
            a = ["-i", src, "-vn", "-map_metadata", "0", "-c:a", enc, "-ar", str(sr), "-ac", str(ch)]
            return a + ([] if ext in ("flac", "wav") else ["-b:a", "%sk" % kbps]), muxer
        out_ext = ext
    elif kind == "video":
        ext, vc, ac, muxer = CONV_VIDEO.get(vals[0] if vals else "MP4", CONV_VIDEO["MP4"])
        need_encoder(vc)
        need_encoder(ac)
        res = vals[1] if len(vals) > 1 else "Original"
        qi = {"High": 0, "Medium": 1}.get(vals[2] if len(vals) > 2 else "High", 2)
        fps = (vals[3] if len(vals) > 3 else "Original").split(" ")[0]
        noaudio = (vals[4] if len(vals) > 4 else "Keep") == "Remove"

        def build(src, tmp):
            a = ["-i", src, "-map_metadata", "0", "-c:v", vc]
            a += ["-crf", str(CRF[vc][qi])] + (["-b:v", "0"] if vc == "libvpx-vp9" else []) if vc != "mpeg4" else ["-q:v", str(CRF[vc][qi])]
            if vc == "libx264":
                a += ["-pix_fmt", "yuv420p"]
            if res in ("1080p", "720p", "480p"):
                a += ["-vf", "scale=-2:%s" % res[:-1]]
            if fps.isdigit():
                a += ["-r", fps]
            a += ["-an"] if noaudio else ["-c:a", ac]
            return a, muxer
        out_ext = ext
    elif kind == "image":
        need_pillow()
        fmt = (vals[0] if vals else "JPG").upper()
        qual = {"High": 95, "Medium": 80, "Low": 60}.get(vals[1] if len(vals) > 1 else "High", 95)
        scale = {"50%": 0.5, "25%": 0.25}.get(vals[2] if len(vals) > 2 else "Original", 1.0)
        out_ext = {"JPG": "jpg", "PNG": "png", "WEBP": "webp", "AVIF": "avif"}.get(fmt, "jpg")
    else:
        raise ApiError("Unknown conversion")

    def run(job):
        cx.job = job
        if kind == "image":
            done, failed = 0, []
            for i, e in enumerate(ents):
                job.check()
                job.set(msg="Converting %s (%d/%d)" % (e["n"], i + 1, len(ents)), pct=i * 100.0 / len(ents))
                t = tmp_file("." + out_ext)
                try:
                    img = load_image(e["path"])
                    if scale != 1.0:
                        img = img.resize((max(1, int(img.width * scale)), max(1, int(img.height * scale))), resample())
                    if out_ext == "jpg":
                        img = rgb(img)
                    img.save(t, {"jpg": "JPEG", "png": "PNG", "webp": "WEBP", "avif": "AVIF"}[out_ext], **({} if out_ext == "png" else {"quality": qual}))
                    final = emit_local_file(cx, parent_of(e["path"]), "%s.%s" % (os.path.splitext(e["n"])[0], out_ext), t)
                    job.say("%s -> %s" % (e["n"], base_of(final)))
                    e["_out"] = final
                    done += 1
                except Cancelled:
                    raise
                except (ApiError, OSError, ValueError, KeyError) as ex:
                    failed.append({"path": e["path"], "error": ex.msg if isinstance(ex, ApiError) else "Cannot write %s: %s" % (out_ext.upper(), ex)})
                finally:
                    if os.path.exists(t):
                        os.remove(t)
        else:
            done, failed = convert_files(cx, job, ents, build, out_ext, "Converting")
        if not keep and done:
            bad = {f["path"] for f in failed}
            for e in ents:
                if e["path"] not in bad:
                    try:
                        delete_path(cx, e["path"])
                    except ApiError as ex:
                        job.say("Could not remove original %s: %s" % (e["n"], ex.msg))
        return {"ok": True, "done": done, "failed": failed, "notes": cx.notes}

    return {"ok": True, "job": Jobs.start("convert", sid, run).id}


# ===== 11. androidfs ENGINE (virtual disk-image archive) =====

MAGIC_RO = 0x54495441    # "ATIT"
MAGIC_META = 0x4D455441  # "ATEM"
AFS_NAME = "androidfs.bin"
_afs_backed = set()
_afs_opened = set()
_parts = {}
_parts_lock = threading.Lock()
_wlocks = collections.defaultdict(threading.Lock)


def atomic_write(path, data):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    tmp = path + ".tmp"
    with open(tmp, "wb") as f:
        f.write(data)
    os.replace(tmp, path)


def afs_backup(path, base_dir):
    """Copy an overlay block once per run, before it is modified (newest 10 runs kept)."""
    if path in _afs_backed or not os.path.isfile(path):
        return
    _afs_backed.add(path)
    dst = os.path.join(backup_run_dir(), "androidfs", os.path.relpath(path, base_dir))
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    shutil.copy2(path, dst)


class Slice:
    """Bounded reader over a range of readonly.bin."""

    def __init__(self, f, offset, size, own=True):
        self.f, self.left, self.own = f, size, own
        if offset is not None:
            self.f.seek(offset)

    def read(self, n=-1):
        if n < 0 or n > self.left:
            n = self.left
        d = self.f.read(n)
        self.left -= len(d)
        return d

    def close(self):
        if self.own:
            self.f.close()


class ChunkReader:
    """File-like read() over an iterator of byte chunks (for write_inode)."""

    def __init__(self, chunks):
        self.it, self.buf = iter(chunks), b""

    def read(self, n=-1):
        while n < 0 or len(self.buf) < n:
            try:
                self.buf += next(self.it)
            except StopIteration:
                break
        if n < 0:
            out, self.buf = self.buf, b""
        else:
            out, self.buf = self.buf[:n], self.buf[n:]
        return out

    def close(self):
        pass


STATE_FILE = "afs_editor_state.json"   # shared with fileV.py: names hidden from base-image folders
HEX8 = re.compile(r"[0-9a-f]{8}")
ORPHANS = "@orphans"


def parse_bin_dir(data, strict=False):
    """readonly.bin style folder data: <u32 len><name\\0><u64 child> ...  ->  [(name, inode, high bits)].
    The child field is 64 bit: the low 32 bits are the inode, the high 32 bits are flags.
    (Reading it as one big number made every such entry look like a missing inode.)"""
    out, p, n = [], 0, len(data)
    while p + 4 <= n:
        nl = struct.unpack_from("<I", data, p)[0]
        p += 4
        if nl == 0 or p + nl + 8 > n:
            return None if strict else out
        raw = data[p:p + nl]
        if strict and (nl < 2 or nl > 256 or raw[-1] != 0 or b"\0" in raw[:-1]):
            return None
        try:
            name = raw[:-1].decode("utf-8")
        except UnicodeDecodeError:
            if strict:
                return None
            name = raw[:-1].decode("utf-8", SE)
        if strict and (any(ord(c) < 32 for c in name) or "/" in name):
            return None
        p += nl
        v = struct.unpack_from("<Q", data, p)[0]
        p += 8
        if strict and (v & 0xFFFFFFFF) > 0x3FFFFFF:
            return None
        out.append((name, v & 0xFFFFFFFF, v >> 32))
    if strict and (p != n or not out):
        return None
    return out


def _parse_fs_dir_once(data, pad):
    out, p, n = [], 0, len(data)
    while p + 12 <= n:
        child = struct.unpack_from("<Q", data, p)[0]
        nl = struct.unpack_from("<I", data, p + 8)[0]
        if nl < 2 or nl > 1024 or p + 12 + nl > n:
            break
        raw = data[p + 12:p + 12 + nl]
        if raw[-1] != 0 or b"\0" in raw[:-1]:
            break
        name = raw[:-1].decode("utf-8", "replace")
        if "/" in name or any(ord(c) < 32 for c in name):
            break
        out.append((name, child & 0xFFFFFFFF, child >> 32))
        p += 12 + nl
        if pad:
            p = (p + 3) & ~3
    return out


def parse_fs_dir(data):
    """fscache.bin style folder data: <u64 child><u32 len><name\\0> ... (with or without 4-byte padding)."""
    a = _parse_fs_dir_once(data, False)
    b = _parse_fs_dir_once(data, True)
    return b if len(b) > len(a) else a


def parse_text_dir(data):
    """Plain-text folder block: one 'name=inode' per line."""
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        return []
    out = []
    for line in text.splitlines():
        name, sep, val = line.partition("=")
        if not sep or not name or "/" in name or not val.strip().isdigit():
            return []
        out.append((name, int(val), 0))
    return out


def parse_overlay_dir(raw):
    """Folder block of any of the three encodings. Strict checks first so one format is never read as another."""
    ents = parse_bin_dir(raw, True)
    if ents is not None:
        return ents
    return parse_text_dir(raw) or parse_fs_dir(raw) or parse_bin_dir(raw)


def dir_format_of(raw):
    if not raw:
        return None
    if parse_bin_dir(raw, True) is not None:
        return "bin"
    if parse_text_dir(raw):
        return "text"
    if parse_fs_dir(raw):
        return "fs"
    return None


def encode_dir(entries, fmt="bin"):
    """[(name, inode, high bits)] -> folder block bytes."""
    if fmt == "text":
        return "".join("%s=%d\n" % (n, c) for n, c, _h in entries).encode("utf-8", SE)
    out = bytearray()
    for n, c, h in entries:
        nb = n.encode("utf-8", SE)
        val = ((h & 0xFFFFFFFF) << 32) | (c & 0xFFFFFFFF)
        if fmt == "fs":
            out += struct.pack("<QI", val, len(nb) + 1) + nb + b"\0"
        else:
            out += struct.pack("<I", len(nb) + 1) + nb + b"\0" + struct.pack("<Q", val)
    return bytes(out)


class Part:
    """One partition: an immutable readonly.bin, the fscache.bin index and per-inode overlay files (Appendix B).

    The "data" partition of a backup usually has an (almost) empty readonly.bin: its folders, owners,
    modes and times live in fscache.bin, so every lookup consults base image, fscache index and overlay."""

    def __init__(self, name, base_dir):
        self.name = name
        self.dir = os.path.join(base_dir, name)
        self.base = base_dir
        self.ro = os.path.join(self.dir, "readonly.bin")
        self.recs = []
        if os.path.isfile(self.ro):
            with open(self.ro, "rb") as f:
                head = f.read(64)
                if len(head) == 64:
                    w = struct.unpack("<16I", head)
                    if w[0] == MAGIC_RO and w[6] >= 52:
                        f.seek(w[1])
                        tab = f.read(w[2] * w[6])
                        self.recs = [struct.unpack_from("<13I", tab, i * w[6]) for i in range(len(tab) // w[6])]
        self.N = len(self.recs)
        self.fsptr = []
        self.fs_path = os.path.join(self.dir, "fscache.bin")
        self.fs_size = 0
        self._fs_cache = {}
        self._reach = None
        self._next = None
        self._dfmt = None
        self._lock = threading.RLock()
        self.tomb = {}
        self._load_state()
        self._load_fs()

    # ---- editor state: names removed from folders that still list them in the base image
    @property
    def state_path(self):
        return os.path.join(self.dir, STATE_FILE)

    def _load_state(self):
        try:
            with open(self.state_path, "r", encoding="utf-8") as f:
                d = json.load(f)
            self.tomb = {str(k): [str(x) for x in v] for k, v in d.get("hidden", {}).items()}
        except (OSError, ValueError, AttributeError):
            self.tomb = {}

    def save_state(self):
        doc = {"note": "Written by AnTool/fileV. Lists names that were deleted from folders still present "
                       "in readonly.bin or fscache.bin (inode -> names).", "hidden": self.tomb}
        atomic_write(self.state_path, json.dumps(doc, indent=1).encode("utf-8"))

    # ---- fscache.bin: pointer table (inode -> offset of its record)
    def _load_fs(self):
        try:
            self.fs_size = os.path.getsize(self.fs_path)
            with open(self.fs_path, "rb") as f:
                head = f.read(64)
                if len(head) < 64:
                    return
                w = struct.unpack("<16I", head)
                if w[0] != MAGIC_RO or w[1] < 0x40 or w[4] <= w[1] or w[4] > self.fs_size:
                    return
                f.seek(w[1])
                tab = f.read(min(w[4] - w[1], 16 << 20))
            self.fsptr = list(struct.unpack("<%dI" % (len(tab) // 4), tab[:len(tab) // 4 * 4]))
        except (OSError, struct.error):
            self.fsptr = []

    def _fs_read(self, off, n):
        with open(self.fs_path, "rb") as f:
            f.seek(off)
            return f.read(n)

    def fs(self, i):
        """Record of inode i from fscache.bin: mode, owner, times, size and (for folders) its entries."""
        if i in self._fs_cache:
            return self._fs_cache[i]
        rec = None
        if 0 <= i < len(self.fsptr) and self.fsptr[i]:
            try:
                ptr = self.fsptr[i]
                buf = self._fs_read(ptr, 8192)
                if len(buf) >= 0x44:
                    ino = struct.unpack_from("<I", buf, 4)[0]
                    size = struct.unpack_from("<Q", buf, 0x0C)[0]
                    mode, uid, gid, nlink = struct.unpack_from("<4I", buf, 0x14)
                    at, mt, ct = struct.unpack_from("<3I", buf, 0x24)
                    nattr = struct.unpack_from("<I", buf, 0x40)[0]
                    if nattr < 64 and size < (1 << 40) and mode:
                        if len(buf) < 0x44 + nattr * 300:
                            buf += self._fs_read(ptr + len(buf), nattr * 300)
                        p = 0x44
                        for _ in range(nattr):
                            e = buf.index(b"\0", p)
                            ln = struct.unpack_from("<I", buf, e + 1)[0]
                            p = e + 5 + ln
                        entries = []
                        if stat.S_ISDIR(mode):
                            total = struct.unpack_from("<I", self._fs_read(ptr - 12, 4), 0)[0]
                            room = total - 16 - p
                            if 0 < room <= (80 << 20):
                                entries = parse_fs_dir(self._fs_read(ptr + p, room))
                        rec = dict(id=ino, size=size, mode=mode, uid=uid, gid=gid, nlink=nlink,
                                   atime=at, mtime=mt, ctime=ct, entries=entries)
            except (OSError, struct.error, ValueError):
                rec = self._fs_fallback(i)
        self._fs_cache[i] = rec
        return rec

    def _fs_fallback(self, i):
        """Same record, but the attribute block could not be walked: read the fixed part and hunt for entries."""
        try:
            ptr = self.fsptr[i]
            buf = self._fs_read(ptr - 16, 16 + 0x44)
            total = struct.unpack_from("<I", buf, 4)[0]
            size = struct.unpack_from("<Q", buf, 16 + 0x0C)[0]
            mode, uid, gid, nlink = struct.unpack_from("<4I", buf, 16 + 0x14)
            at, mt, ct = struct.unpack_from("<3I", buf, 16 + 0x24)
            entries = []
            if stat.S_ISDIR(mode) and 16 + 0x44 < total <= (80 << 20):
                tail = self._fs_read(ptr - 16 + 16 + 0x44, total - 16 - 0x44)
                for k in range(0, min(len(tail), 1024)):
                    entries = parse_fs_dir(tail[k:])
                    if entries:
                        break
            return dict(id=struct.unpack_from("<I", buf, 16 + 4)[0], size=size, mode=mode, uid=uid, gid=gid,
                        nlink=nlink, atime=at, mtime=mt, ctime=ct, entries=entries)
        except (OSError, struct.error, IndexError):
            return None

    # ---- where things live
    def bpath(self, i):
        return os.path.join(self.dir, "%08x" % (i >> 12), "%08x" % i)

    def block_size(self, i):
        try:
            return os.stat(self.bpath(i)).st_size
        except OSError:
            return None

    def has_block(self, i):
        return os.path.isfile(self.bpath(i))

    def has_meta(self, i):
        return os.path.isfile(self.bpath(i) + ".metadata")

    def exists(self, i):
        return i < self.N or self.has_block(i) or self.has_meta(i) or self.fs(i) is not None

    def chunks(self):
        try:
            return sorted(n for n in os.listdir(self.dir) if HEX8.fullmatch(n) and os.path.isdir(os.path.join(self.dir, n)))
        except OSError:
            return []

    def _meta(self, i):
        try:
            with open(self.bpath(i) + ".metadata", "rb") as f:
                raw = f.read()
        except OSError:
            return None
        if len(raw) >= 48:
            w = struct.unpack_from("<12I", raw, 0)
            if w[0] == MAGIC_META:
                return w, raw[48:]
        return None

    def source(self, i):
        """'overlay' (own block), 'base' (readonly.bin) or 'none'.
        The Android app leaves an EMPTY placeholder block next to a .metadata file for files whose data is
        still in readonly.bin; such a block must not hide the real data. A block that this tool emptied on
        purpose says so in its metadata (size 0)."""
        bs = self.block_size(i)
        r = self.recs[i] if i < self.N else None
        if bs is None:
            return "base" if r else "none"
        if bs == 0 and r and r[9] > 0:
            m = self._meta(i)
            return "overlay" if (m and m[0][10] == 0) else "base"
        return "overlay"

    def info(self, i, xattr=True):
        rec = self.recs[i] if i < self.N else None
        meta = self._meta(i)
        fr = None if (meta or rec) else self.fs(i)
        if meta:
            w, xa = meta
            d = dict(mode=w[2], uid=w[3], gid=w[4], nlink=w[5], ts=list(w[6:10]), size=w[10], crc=w[11], xattr=xa)
        elif rec:
            xa = b""
            if xattr and rec[12]:
                with open(self.ro, "rb") as f:
                    f.seek(rec[10] + rec[9])
                    xa = f.read(rec[12])
            d = dict(mode=rec[0], uid=rec[1], gid=rec[2], nlink=rec[3], ts=list(rec[4:8]), size=rec[9], crc=rec[11], xattr=xa)
        elif fr:
            d = dict(mode=fr["mode"], uid=fr["uid"], gid=fr["gid"], nlink=fr["nlink"],
                     ts=[fr["atime"], fr["mtime"], fr["ctime"], fr["ctime"]], size=fr["size"], crc=0, xattr=b"")
        else:
            t = int(time.time())
            mode = 0o40755 if i == 0 else 0o100644
            bs = self.block_size(i)
            if i and bs and bs <= (1 << 20):  # unknown inode whose block is a folder listing
                with open(self.bpath(i), "rb") as f:
                    if dir_format_of(f.read(1 << 20)):
                        mode = 0o40755
            d = dict(mode=mode, uid=0, gid=0, nlink=1, ts=[t] * 4, size=0, crc=0, xattr=b"")
        src = self.source(i)
        if src == "overlay":
            d["size"] = self.block_size(i) or 0
        elif src == "base":
            d["size"] = rec[9] if rec else d["size"]
        return d

    def open_data(self, i, start=0):
        src = self.source(i)
        if src == "overlay":
            f = open(self.bpath(i), "rb")
            f.seek(start)
            return f
        if src == "base":
            r = self.recs[i]
            return Slice(open(self.ro, "rb"), r[10] + start, max(0, r[9] - start))
        return io.BytesIO(b"")

    def read_all(self, i, limit=None):
        f = self.open_data(i)
        try:
            return f.read() if limit is None else f.read(limit)
        finally:
            f.close()

    # ---- folders
    def dir_entries(self, i, how="merge"):
        """[(name, inode, high bits)]: base image + fscache.bin entries, overridden by the overlay block,
        minus the names this editor deleted."""
        r, bs = (self.recs[i] if i < self.N else None), self.block_size(i)
        base = []
        if r and r[9] > 0:
            f = Slice(open(self.ro, "rb"), r[10], r[9])
            try:
                base = parse_bin_dir(f.read())
            finally:
                f.close()
        if not base:
            fr = self.fs(i)
            if fr and fr["entries"]:
                base = list(fr["entries"])
        ov = []
        if bs:
            with open(self.bpath(i), "rb") as f:
                ov = parse_overlay_dir(f.read(80 << 20))
        if how == "base":
            return base
        if how == "overlay":
            return ov if bs is not None else base
        out = list(base)
        where = {e[0]: k for k, e in enumerate(out)}
        for e in ov:
            if e[0] in where:
                out[where[e[0]]] = e
            else:
                where[e[0]] = len(out)
                out.append(e)
        hide = self.tomb.get(str(i))
        if hide:
            hs, ovn = set(hide), {e[0] for e in ov}
            out = [e for e in out if e[0] not in hs or e[0] in ovn]
        return out

    def children(self, i):
        return [[n, c] for n, c, _h in self.dir_entries(i)]

    def reachable(self):
        if self._reach is None:
            seen, todo = {0}, [0]
            while todo:
                cur = todo.pop()
                try:
                    if not stat.S_ISDIR(self.info(cur, False)["mode"]):
                        continue
                    kids = self.dir_entries(cur)
                except (OSError, struct.error, ValueError):
                    continue
                for n, c, _h in kids:
                    if n not in (".", "..") and c not in seen:
                        seen.add(c)
                        todo.append(c)
            self._reach = seen
        return self._reach

    def all_ids(self):
        ids = set(range(self.N))
        for c in self.chunks():
            try:
                ids.update(int(n[:8], 16) for n in os.listdir(os.path.join(self.dir, c)) if HEX8.fullmatch(n[:8]))
            except OSError:
                pass
        ids.update(k for k, v in enumerate(self.fsptr) if v)
        return sorted(ids)

    def orphans(self):
        """Top-level inodes that no folder reaches (a lost root, a folder missing from its parent...)."""
        reach = self.reachable()
        orph = [i for i in self.all_ids() if i not in reach and (self.block_size(i) is not None or i < self.N or self.fs(i))]
        inside = set()
        for i in orph:
            try:
                if stat.S_ISDIR(self.info(i, False)["mode"]):
                    inside.update(c for n, c, _h in self.dir_entries(i) if n not in (".", ".."))
            except (OSError, struct.error, ValueError):
                pass
        return [i for i in orph if i not in inside] or orph

    # ---- writing (overlay files only)
    def write_meta(self, i, d):
        hdr = struct.pack("<12I", MAGIC_META, 0x30, d["mode"] & 0xFFFFFFFF, d["uid"], d["gid"], d["nlink"],
                          *d["ts"], d["size"] & 0xFFFFFFFF, d["crc"])
        atomic_write(self.bpath(i) + ".metadata", hdr + d["xattr"])

    def write_inode(self, i, src, d, touch=True):
        if isinstance(src, (bytes, bytearray)):
            src = io.BytesIO(src)
        bp = self.bpath(i)
        os.makedirs(os.path.dirname(bp), exist_ok=True)
        tmp = bp + ".tmp"
        crc = size = 0
        with open(tmp, "wb") as out:
            while True:
                b = src.read(1 << 20)
                if not b:
                    break
                out.write(b)
                crc = zlib.crc32(b, crc)
                size += len(b)
        src.close()
        d["size"], d["crc"] = size, crc & 0xFFFFFFFF
        if touch:
            now = int(time.time())
            d["ts"][1] = d["ts"][2] = now
        os.replace(tmp, bp)
        self.write_meta(i, d)
        self._fs_cache.pop(i, None)
        self._reach = None

    def alloc_inode(self):
        """Next free inode. Never trusts the superblock counter alone: it can lag behind the inodes that
        already exist in readonly.bin, fscache.bin or the overlay, and reusing one would overwrite real data."""
        with self._lock:
            if self._next is None:
                top = 0
                for c in self.chunks():
                    try:
                        for n in os.listdir(os.path.join(self.dir, c)):
                            if HEX8.fullmatch(n[:8]):
                                top = max(top, int(n[:8], 16))
                    except OSError:
                        pass
                self._next = max(top + 1, self.N, len(self.fsptr), 1)
            self._next = max(self._next, self.sb_next())
            i = self._next
            self._next += 1
            return i

    def new_inode(self, parent, src, mode, uid=None, gid=None, i=None):
        """Write a data block + metadata for a fresh inode. The superblock counter is bumped by the caller
        after the parent directory block is saved (data block -> directory block -> counter)."""
        pd = self.info(parent)
        i = self.alloc_inode() if i is None else i
        now = int(time.time())
        d = dict(mode=mode, uid=pd["uid"] if uid is None else uid, gid=pd["gid"] if gid is None else gid,
                 nlink=1, ts=[now] * 4, size=0, crc=0, xattr=pd["xattr"])
        self.write_inode(i, src, d, touch=False)
        return i

    def sb_next(self):
        try:
            with open(os.path.join(self.dir, "superblock.bin"), "rb") as f:
                d = f.read(16)
            if d[:4] == b"BPUS" and len(d) >= 12:
                return struct.unpack_from("<I", d, 8)[0]
        except OSError:
            pass
        return max(self.N, len(self.fsptr))

    def set_sb_next(self, v):
        p = os.path.join(self.dir, "superblock.bin")
        try:
            with open(p, "rb") as f:
                d = bytearray(f.read())
        except OSError:
            d = bytearray(struct.pack("<4sIII", b"BPUS", 16, 0, 0))
        if len(d) < 12:
            d = bytearray(struct.pack("<4sIII", b"BPUS", 16, 0, 0))
        struct.pack_into("<I", d, 8, v)
        atomic_write(p, bytes(d))

    def dir_format(self, i):
        """Encoding of folder i's overlay block; folders without one follow the root's, else 'bin'."""
        for k in (i, 0):
            if self.block_size(k):
                with open(self.bpath(k), "rb") as f:
                    fmt = dir_format_of(f.read(1 << 20))
                if fmt:
                    return fmt
        return "bin"

    def save_dir(self, i, entries):
        """Write the COMPLETE entry list of folder i. Names the base image or fscache.bin still list are
        remembered as hidden, so a deleted or renamed entry does not come back."""
        with self._lock:
            hm = {(n, c): h for n, c, h in self.dir_entries(i)}
            trip = [(n, c, hm.get((n, c), 0)) for n, c in entries]
            fmt = self.dir_format(i)
            self.write_inode(i, encode_dir(trip, fmt), self.info(i))
            names = {n for n, _c, _h in trip}
            hide = sorted(n for n, _c, _h in self.dir_entries(i, "base") if n not in names and n not in (".", ".."))
            if hide:
                self.tomb[str(i)] = hide
            elif self.tomb.pop(str(i), None) is None:
                return
            self.save_state()

    def purge(self, i, seen=None):
        """Remove overlay blocks recursively; base-image inodes stay in readonly.bin but become unreachable."""
        seen = set() if seen is None else seen
        if i in seen:
            return
        seen.add(i)
        if stat.S_ISDIR(self.info(i, False)["mode"]):
            for n, c in self.children(i):
                if n not in (".", ".."):
                    self.purge(c, seen)
        if i >= self.N:
            for p in (self.bpath(i), self.bpath(i) + ".metadata"):
                if os.path.isfile(p):
                    os.remove(p)
            self._fs_cache.pop(i, None)
        self._reach = None

    def set_perms(self, i, mode_bits, uid=None, gid=None):
        d = self.info(i)
        d["mode"] = (d["mode"] & ~0o7777) | (mode_bits & 0o7777)
        if uid is not None:
            d["uid"] = uid
        if gid is not None:
            d["gid"] = gid
        d["ts"][2] = int(time.time())
        self.write_meta(i, d)

    def tree_text(self, i=0, prefix="", seen=None, lines=None, cap=400):
        """Folders-first directory tree (debug aid and the optional Verify text)."""
        seen = set() if seen is None else seen
        lines = [] if lines is None else lines
        if i in seen or len(lines) >= cap:
            return lines
        seen.add(i)
        kids = [(n, c) for n, c in self.children(i) if n not in (".", "..")]
        kids.sort(key=lambda k: (not stat.S_ISDIR(self.info(k[1], False)["mode"]), k[0].lower()))
        for k, (n, c) in enumerate(kids):
            last = k == len(kids) - 1
            isdir = stat.S_ISDIR(self.info(c, False)["mode"])
            lines.append("%s%s %s%s" % (prefix, "└──" if last else "├──", "📁" if isdir else "📄", n + ("/" if isdir else "")))
            if isdir:
                self.tree_text(c, prefix + ("    " if last else "│   "), seen, lines, cap)
        return lines


def archive_partitions(adir):
    """Partition folders next to androidfs.bin (those holding readonly.bin or superblock.bin), ROOT first."""
    try:
        names = sorted(n for n in os.listdir(adir) if os.path.isdir(os.path.join(adir, n)) and any(
            os.path.isfile(os.path.join(adir, n, f)) for f in ("readonly.bin", "superblock.bin", "fscache.bin")))
    except OSError:
        return []
    return sorted(names, key=lambda n: (n != "ROOT", n))


def get_part(adir, name):
    key = []
    for f in ("readonly.bin", "fscache.bin", STATE_FILE):
        try:
            st = os.stat(os.path.join(adir, name, f))
            key.append((st.st_mtime_ns, st.st_size))
        except OSError:
            key.append(None)
    key = tuple(key)
    with _parts_lock:
        hit = _parts.get((adir, name))
        if hit and hit[0] == key:
            return hit[1]
    part = Part(name, adir)
    with _parts_lock:
        _parts[(adir, name)] = (key, part)
    return part


def arch_of(path, allow_root=False):
    """ArchiveFS context when path lies inside <dir>/androidfs.bin/ (or is the archive itself with allow_root)."""
    tag = "/" + AFS_NAME
    i = path.find(tag)
    while i != -1:
        end = i + len(tag)
        if end == len(path) or path[end] == "/":
            adir = path[:i] or "/"
            parts = archive_partitions(adir)
            if parts and (end < len(path) or allow_root):
                return ArchiveCtx(join_path(adir, AFS_NAME), adir, parts, [x for x in path[end:].split("/") if x])
        i = path.find(tag, i + 1)
    return None


def archive_mount_rows():
    """Mounts-dialog rows for archives opened in this run."""
    adirs = set(_afs_opened)
    rows = []
    for adir in sorted(adirs):
        for n in archive_partitions(adir):
            p = get_part(adir, n)
            rows.append({"mp": join_path(join_path(adir, AFS_NAME), n), "dev": "readonly.bin",
                         "fs": "androidfs (%d inodes)" % max(p.N, len(p.fsptr), p.sb_next()), "ro": False, "ov": True})
    return rows


def archive_mount_row(mp):
    return any(r["mp"] == mp for r in archive_mount_rows())


def backup_run_dir():
    root = app_dir("backups")
    if _backup_run["id"] is None:
        _backup_run["id"] = time.strftime("%Y%m%d-%H%M%S") + "-" + secrets.token_hex(2)
    d = os.path.join(root, _backup_run["id"])
    os.makedirs(d, exist_ok=True)
    runs = sorted(x for x in os.listdir(root) if os.path.isdir(os.path.join(root, x)))
    for old in runs[:-10]:
        shutil.rmtree(os.path.join(root, old), ignore_errors=True)
    return d


class ArchiveCtx:
    """ArchiveFS driver: every change goes to the overlay, readonly.bin is never written."""

    def __init__(self, apath, adir, parts, rest):
        self.apath, self.adir, self.parts, self.rest = apath, adir, parts, rest
        _afs_opened.add(adir)

    # -- addressing --
    def locate(self, path):
        """(part, inode, parent_inode, name) for a path inside the archive."""
        rest = [x for x in path[len(self.apath):].split("/") if x]
        if not rest:
            raise ApiError("This is the archive itself", 400)
        if rest[0] not in self.parts:
            raise ApiError("Partition not found: %s" % rest[0], 404)
        part = get_part(self.adir, rest[0])
        ino, parent = 0, None
        names = rest[1:]
        if names and names[0] == ORPHANS:
            if len(names) == 1:
                raise ApiError("%s is a virtual folder" % ORPHANS, 400)
            try:
                ino = int(names[1], 16)
            except ValueError:
                raise ApiError("Bad inode id: %s" % names[1], 404)
            if not part.exists(ino):
                raise ApiError("Not found: %s" % path, 404)
            names = names[2:]
        for n in names:
            if not stat.S_ISDIR(part.info(ino, False)["mode"]):
                raise ApiError("Not a folder in androidfs: %s" % path, 404)
            for name, cid in part.children(ino):
                if name == n:
                    parent, ino = ino, cid
                    break
            else:
                raise ApiError("Not found: %s" % path, 404)
        return part, ino, parent, (rest[-1] if len(rest) > 1 else rest[0])

    def is_partition_root(self, path):
        return len([x for x in path[len(self.apath):].split("/") if x]) == 1

    def entry(self, part, ino, name, path):
        d = part.info(ino, False)
        mode = d["mode"]
        e = {"n": name, "d": 1 if stat.S_ISDIR(mode) else 0, "b": d["size"], "m": d["ts"][1], "mode": mode & 0o7777,
             "o": str(d["uid"]), "g": str(d["gid"]), "perm": stat.filemode(mode), "path": path, "ino": ino,
             "ov": 1 if (part.has_block(ino) or part.has_meta(ino)) else 0}
        if stat.S_ISLNK(mode):
            e["l"] = part.read_all(ino, 4096).decode("utf-8", SE)
        return e

    def is_orphans(self, path):
        rest = [x for x in path[len(self.apath):].split("/") if x]
        return len(rest) == 2 and rest[0] in self.parts and rest[1] == ORPHANS

    def stat(self, path):
        if path == self.apath:
            return {"n": AFS_NAME, "d": 1, "b": 0, "m": 0, "mode": 0o755, "o": "0", "g": "0", "perm": "drwxr-xr-x", "path": path}
        if self.is_orphans(path):
            return {"n": ORPHANS, "d": 1, "b": 0, "m": 0, "mode": 0o555, "o": "0", "g": "0", "perm": "dr-xr-xr-x", "path": path}
        try:
            part, ino, _, name = self.locate(path)
        except ApiError as e:
            if e.status == 404:
                return None
            raise
        return self.entry(part, ino, name, path)

    def list(self, path):
        base = {"ok": True, "path": path, "parent": parent_of(path), "afs": self.apath, "afs_parts": len(self.parts)}
        if path == self.apath:
            items = [self.entry(get_part(self.adir, n), 0, n, join_path(path, n)) for n in self.parts]
            return dict(base, items=items)
        if self.is_orphans(path):
            part = get_part(self.adir, [x for x in path[len(self.apath):].split("/") if x][0])
            return dict(base, items=[self.entry(part, c, "%08x" % c, join_path(path, "%08x" % c)) for c in part.orphans()])
        part, ino, _, _ = self.locate(path)
        if not stat.S_ISDIR(part.info(ino, False)["mode"]):
            raise ApiError("Not a folder: %s" % path)
        items = [self.entry(part, c, n, join_path(path, n)) for n, c in part.children(ino)
                 if n not in (".", "..") and part.exists(c)]
        if self.is_partition_root(path) and (part.fsptr or part.chunks()):
            items.append({"n": ORPHANS, "d": 1, "b": 0, "m": 0, "mode": 0o555, "o": "0", "g": "0",
                          "perm": "dr-xr-xr-x", "path": join_path(path, ORPHANS)})
        return dict(base, items=items)

    def walk(self, path):
        """(path, entry) for path and everything below it, parents first, cycle safe."""
        if path == self.apath:
            for n in self.parts:
                yield from self.walk(join_path(path, n))
            return
        part, ino, _, name = self.locate(path)
        seen = set()
        stack = [(ino, path, name)]
        while stack:
            i, p, n = stack.pop()
            if i in seen:
                continue
            seen.add(i)
            e = self.entry(part, i, n, p)
            yield p, e
            if e["d"]:
                kids = [(c, join_path(p, k), k) for k, c in part.children(i) if k not in (".", "..") and part.exists(c)]
                stack.extend(reversed(sorted(kids, key=lambda x: x[2])))

    def tree(self, path):
        return [e for _, e in self.walk(path)]

    def stats(self, path):
        n = b = 0
        for _, e in self.walk(path):
            if not e["d"]:
                n += 1
                b += e["b"]
        return n, b

    def search(self, base, needle, cancel):
        nl, out, deadline = needle.lower(), [], time.time() + SEARCH_SECONDS
        for _, e in self.walk(base):
            if cancel.is_set() or time.time() > deadline or len(out) > SEARCH_LIMIT:
                break
            if nl in e["n"].lower() and e["path"] != base:
                out.append(e)
        return {"ok": True, "items": out[:SEARCH_LIMIT], "truncated": len(out) > SEARCH_LIMIT}

    # -- reading --
    def read(self, path, limit=None):
        part, ino, _, _ = self.locate(path)
        if stat.S_ISDIR(part.info(ino, False)["mode"]):
            raise ApiError("%s is a folder" % path)
        return part.read_all(ino, limit)

    def chunks(self, path, start, length, size):
        part, ino, _, _ = self.locate(path)
        f = part.open_data(ino, start)
        try:
            left = length
            while left is None or left > 0:
                b = f.read(size if left is None else min(size, left))
                if not b:
                    break
                if left is not None:
                    left -= len(b)
                yield b
        finally:
            f.close()

    # -- changes (overlay only) --
    def add_entry(self, part, parent, name, ino, is_dir):
        """data block is already written -> save the directory block -> bump the superblock counter."""
        kids = part.children(parent)
        if any(n == name for n, _ in kids):
            raise ApiError("Name already exists", 409)
        kids.append([name, ino])
        part.save_dir(parent, kids)
        part.set_sb_next(max(part.sb_next(), ino + 1))

    def create(self, path, is_dir):
        parent_path, name = parent_of(path), base_of(path)
        if parent_path == self.apath:
            raise ApiError("Partitions cannot be created here")
        part, pino, _, _ = self.locate(parent_path)
        with _wlocks[part.dir]:
            if any(n == name for n, _ in part.children(pino)):
                raise ApiError("Folder already exists" if is_dir else "File already exists", 409)
            i = part.alloc_inode()
            if is_dir:
                data = b""
                if any(n == "." for n, _ in part.children(pino)):  # mimic the image: its folders carry . and ..
                    data = b"".join(struct.pack("<I", len(n.encode()) + 1) + n.encode() + b"\0" + struct.pack("<Q", c)
                                    for n, c in ((".", i), ("..", pino)))
                part.new_inode(pino, data, 0o40755, i=i)
            else:
                part.new_inode(pino, b"", 0o100644, i=i)
            self.add_entry(part, pino, name, i, is_dir)
        return {"ok": True, "path": path, "name": name}

    def rename(self, path, new_name):
        if self.is_partition_root(path):
            raise ApiError("Cannot rename a partition root.")
        part, ino, parent, name = self.locate(path)
        if parent is None:
            raise ApiError("A lost item has no parent folder; copy it out or move it into a real folder first.")
        with _wlocks[part.dir]:
            kids = part.children(parent)
            if any(n == new_name for n, _ in kids):
                raise ApiError("Name already exists", 409)
            part.save_dir(parent, [[new_name if c == ino and n == name else n, c] for n, c in kids])
        return {"ok": True, "path": join_path(parent_of(path), new_name), "name": new_name}

    def delete(self, path):
        if self.is_partition_root(path):
            raise ApiError("A partition root cannot be deleted or moved.")
        part, ino, parent, name = self.locate(path)
        if parent is None:
            raise ApiError("A lost item has no parent folder, so it cannot be deleted here.")
        with _wlocks[part.dir]:
            part.save_dir(parent, [[n, c] for n, c in part.children(parent) if not (n == name and c == ino)])
            part.purge(ino)
        return "androidfs"

    def save(self, path, data):
        part, ino, _, _ = self.locate(path)
        if stat.S_ISDIR(part.info(ino, False)["mode"]):
            raise ApiError("%s is a folder" % path)
        with _wlocks[part.dir]:
            afs_backup(part.bpath(ino), self.adir)
            part.write_inode(ino, data, part.info(ino))
        return len(data)

    def import_chunks(self, dst, chunks):
        parent_path, name = parent_of(dst), base_of(dst)
        part, pino, _, _ = self.locate(parent_path)
        with _wlocks[part.dir]:
            if any(n == name for n, _ in part.children(pino)):
                raise ApiError("Name already exists", 409)
            i = part.alloc_inode()
            part.new_inode(pino, ChunkReader(chunks), 0o100644, i=i)
            self.add_entry(part, pino, name, i, False)

    def chmod(self, path, mode_spec, owner, recursive, file_spec="", dir_spec=""):
        if owner and not re.match(r"^\d+(:\d+)?$", owner.strip()):
            raise ApiError("Owner must be numeric uid[:gid] inside androidfs.")
        uid = gid = None
        if owner:
            u, _, g = owner.partition(":")
            uid, gid = int(u), (int(g) if g else None)
        part, ino, _, _ = self.locate(path)

        def apply(i, is_top):
            d = part.info(i, False)
            isdir = stat.S_ISDIR(d["mode"])
            spec = mode_spec if is_top else (dir_spec if isdir else file_spec) or (mode_spec if not (file_spec or dir_spec) else "")
            bits = parse_mode_spec(spec, d["mode"], isdir) if spec else d["mode"] & 0o7777
            part.set_perms(i, bits, uid, gid)

        with _wlocks[part.dir]:
            apply(ino, True)
            if recursive and stat.S_ISDIR(part.info(ino, False)["mode"]):
                seen, stack = {ino}, [ino]
                while stack:
                    for n, c in part.children(stack.pop()):
                        if n in (".", "..") or c in seen or not part.exists(c):
                            continue
                        seen.add(c)
                        apply(c, False)
                        if stat.S_ISDIR(part.info(c, False)["mode"]):
                            stack.append(c)
        return {"ok": True, "item": self.stat(path), "note": "androidfs metadata updated (overlay)"}

    # -- verify --
    def verify(self, want_tree=False):
        out = []
        for n in self.parts:
            part = get_part(self.adir, n)
            problems, seen, inodes, overlay, maxino = [], set(), 0, 0, 0
            stack = [(0, "/", frozenset())]
            while stack:
                i, p, anc = stack.pop()
                if i in anc:
                    problems.append("directory cycle at %s" % p)
                    continue
                if i in seen:
                    continue
                seen.add(i)
                maxino = max(maxino, i)
                if not part.exists(i):
                    problems.append("%s points to missing inode %d" % (p, i))
                    continue
                inodes += 1
                if part.has_block(i) or part.has_meta(i):
                    overlay += 1
                if part.has_block(i) and part.has_meta(i) and part.source(i) == "overlay":
                    crc = 0
                    with open(part.bpath(i), "rb") as f:
                        for b in iter(lambda: f.read(1 << 20), b""):
                            crc = zlib.crc32(b, crc)
                    with open(part.bpath(i) + ".metadata", "rb") as f:
                        meta = struct.unpack_from("<12I", f.read(48))
                    if meta[10] != os.path.getsize(part.bpath(i)) & 0xFFFFFFFF:
                        problems.append("%s: block size %d differs from metadata size %d" % (p, os.path.getsize(part.bpath(i)), meta[10]))
                    if meta[11] != crc & 0xFFFFFFFF:
                        problems.append("%s: CRC32 differs from metadata" % p)
                if stat.S_ISDIR(part.info(i, False)["mode"]):
                    for k, c in part.children(i):
                        if k not in (".", ".."):
                            stack.append((c, join_path(p, k), anc | {i}))
            if part.sb_next() < maxino + 1:
                problems.append("superblock next inode %d is not above the highest inode %d" % (part.sb_next(), maxino))
            item = {"name": n, "inodes": inodes, "overlay": overlay, "problems": problems}
            if want_tree:
                item["tree"] = "\n".join(part.tree_text())
            out.append(item)
        return out


def api_afs_verify(path, want_tree=False):
    ctx = arch_of(clean_path(path), True)
    if ctx is None:
        raise ApiError("Not an androidfs archive: %s" % path, 404)
    return {"ok": True, "partitions": ctx.verify(want_tree)}


# ===== 12. HTTP LAYER AND API ROUTES (Sections 8 and 9) =====

# --- HTTP layer: sessions, limiter, handler, server ---

SESSION_COOKIE = "fv_session"
APP_HTML = ""
STREAM_SEM = threading.BoundedSemaphore(MAX_STREAMS)
ARCHIVE_SEM = threading.BoundedSemaphore(4)

CSP_PAGE = ("default-src 'self'; script-src 'self' 'unsafe-inline'; "
            "style-src 'self' 'unsafe-inline' https://fonts.googleapis.com https://cdnjs.cloudflare.com; "
            "font-src 'self' data: https://fonts.gstatic.com https://cdnjs.cloudflare.com; "
            "img-src 'self' data: blob:; media-src 'self' blob:; connect-src 'self'; "
            "frame-src 'self' about: blob:; frame-ancestors 'none'; base-uri 'none'; form-action 'none'")
CSP_FILE = "sandbox; default-src 'none'; style-src 'unsafe-inline'; img-src data:"


def local_ip():
    """LAN address: a UDP 'connect' sends nothing but reveals the outgoing interface."""
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.settimeout(1)
        s.connect(("8.8.8.8", 80))
        ip = s.getsockname()[0]
        s.close()
        if ip and not ip.startswith("127.") and ip != "0.0.0.0":
            return ip
    except OSError:
        pass
    try:
        ip = socket.gethostbyname(socket.gethostname())
        if ip and not ip.startswith("127."):
            return ip
    except OSError:
        pass
    return None


class Sessions:
    _d = {}
    _search = {}
    _l = threading.Lock()

    @classmethod
    def new(cls):
        t = secrets.token_urlsafe(32)
        now = time.time()
        exp = now + SESSION_TTL
        with cls._l:
            for k in [k for k, v in cls._d.items() if v < now]:
                del cls._d[k]
                cls._search.pop(k, None)
            cls._d[t] = exp
        try:
            _init_suite_modules()
            _suite_db.save_session(t, exp)
        except Exception:
            pass
        return t

    @classmethod
    def valid(cls, t):
        now = time.time()
        with cls._l:
            e = cls._d.get(t)
            if e is not None:
                if e < now:
                    del cls._d[t]
                    return False
                return True
        try:
            _init_suite_modules()
            exp = _suite_db.check_session(t)
            if exp is not None and exp >= now:
                with cls._l:
                    cls._d[t] = exp
                return True
        except Exception:
            pass
        return False

    @classmethod
    def drop(cls, t):
        with cls._l:
            cls._d.pop(t, None)
            ev = cls._search.pop(t, None)
        try:
            _init_suite_modules()
            _suite_db.delete_session(t)
        except Exception:
            pass
        if ev:
            ev.set()
    @classmethod
    def clear_all(cls):
        with cls._l:
            cls._d.clear()
            evs = list(cls._search.values())
            cls._search.clear()
        for ev in evs:
            ev.set()
        try:
            _init_suite_modules()
            _suite_db.clear_sessions()
        except Exception:
            pass

    @classmethod
    def search_token(cls, t):
        """One current search per session: a newer search cancels the older one."""
        ev = threading.Event()
        with cls._l:
            old = cls._search.get(t)
            cls._search[t] = ev
        if old:
            old.set()
        return ev


class Limiter:
    """Per-IP and global brute-force protection for the PIN."""
    _l = threading.Lock()
    _ip = {}
    _g = [0, 0.0]

    @classmethod
    def locked(cls, ip):
        now = time.time()
        with cls._l:
            w = max(cls._ip.get(ip, [0, 0.0])[1], cls._g[1]) - now
        return int(w) + 1 if w > 0 else 0

    @classmethod
    def fail(cls, ip):
        now = time.time()
        with cls._l:
            c = cls._ip.setdefault(ip, [0, 0.0])
            c[0] += 1
            if c[0] % 5 == 0:
                c[1] = now + min(30 * (2 ** (c[0] // 5 - 1)), 900)
            cls._g[0] += 1
            if cls._g[0] % 25 == 0:
                cls._g[1] = now + 120
            return min(c[0], 5) * 0.4

    @classmethod
    def ok(cls, ip):
        with cls._l:
            cls._ip.pop(ip, None)


def auth_mode():
    """Smart auth detector: digits only (0-9) -> 'pin'; letters/symbols/mixed -> 'psk'."""
    return "pin" if (PIN and re.fullmatch(r"[0-9]+", PIN)) else "psk"


LOGIN_HTML = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1.0, maximum-scale=1.0, user-scalable=no">
<meta name="theme-color" id="tc-meta" content="#0D1117">
<title>FileVault · Locked</title>
<link href="https://fonts.googleapis.com/css2?family=Outfit:wght@400;500;600;700;800&family=JetBrains+Mono:wght@500;700&display=swap" rel="stylesheet">
<style>
:root{--bg:#0D1117;--surface:#161B22;--surface2:#21262D;--border:#30363D;--accent:#3FB950;--on-accent:#041407;--dim:rgba(63,185,80,.15);--glow1:rgba(63,185,80,.18);--glow2:rgba(88,166,255,.10);--text:#C9D1D9;--text2:#8B949E;--danger:#F85149;--danger-dim:rgba(248,81,73,.16)}
*{box-sizing:border-box;margin:0;padding:0;-webkit-tap-highlight-color:transparent}
html,body{height:100%}
body{font-family:'Outfit',system-ui,-apple-system,Segoe UI,Roboto,sans-serif;background:var(--bg);color:var(--text);display:flex;align-items:center;justify-content:center;min-height:100dvh;padding:16px;-webkit-font-smoothing:antialiased;overflow:hidden}
body::before{content:'';position:fixed;inset:-30%;background:radial-gradient(circle at 25% 25%,var(--glow1),transparent 42%),radial-gradient(circle at 80% 80%,var(--glow2),transparent 42%);filter:blur(60px);z-index:-1;pointer-events:none}
.card{width:100%;max-width:340px;background:var(--surface);border:1px solid var(--border);border-radius:22px;padding:28px 22px 24px;text-align:center;box-shadow:0 18px 60px rgba(0,0,0,.45)}
.logo{width:56px;height:56px;border-radius:16px;background:var(--dim);color:var(--accent);display:flex;align-items:center;justify-content:center;margin:0 auto 14px;transition:background .18s,color .18s,transform .18s}
.card.ok .logo{background:var(--accent);color:var(--on-accent);transform:scale(1.06)}
.card.shake .logo{background:var(--danger-dim);color:var(--danger)}
h1{font-size:1.45rem;font-weight:800;letter-spacing:-.01em}
.sub{font-size:.82rem;color:var(--text2);margin:6px 0 22px;line-height:1.45}
.dots{display:flex;gap:12px;justify-content:center;flex-wrap:wrap;min-height:18px;margin-bottom:10px}
.dots.compact{gap:7px}
.dots i{width:14px;height:14px;border-radius:50%;border:2px solid var(--border);transition:background .12s,border-color .12s,transform .12s}
.dots.compact i{width:10px;height:10px}
.dots i.on{background:var(--accent);border-color:var(--accent);transform:scale(1.15)}
.card.shake .dots{animation:shake .4s}
.card.shake .dots i{border-color:var(--danger)}
.card.shake .dots i.on{background:var(--danger);border-color:var(--danger)}
@keyframes shake{20%,60%{transform:translateX(-8px)}40%,80%{transform:translateX(8px)}}
.msg{min-height:20px;font-size:.78rem;color:var(--danger);margin-bottom:16px;font-weight:600}
.msg.ok{color:var(--accent)}
.msg.muted{color:var(--text2)}
.pad{display:grid;grid-template-columns:repeat(3,1fr);gap:10px;user-select:none}
.pad button{height:58px;border-radius:14px;border:1px solid var(--border);background:var(--surface2);color:var(--text);font-family:'JetBrains Mono',ui-monospace,SFMono-Regular,Menlo,monospace;font-size:1.35rem;font-weight:700;cursor:pointer;transition:background .1s,transform .08s,border-color .1s,color .1s;display:flex;align-items:center;justify-content:center}
.pad button:hover:not(:disabled){border-color:var(--accent);background:var(--dim);color:var(--accent)}
.pad button:active:not(:disabled){background:var(--dim);border-color:var(--accent);color:var(--accent);transform:scale(.95)}
.pad button:disabled{opacity:.42;cursor:not-allowed}
.pad button.ghost{background:transparent;border-color:transparent;color:var(--text2);font-family:'Outfit',system-ui,sans-serif;font-size:.9rem;font-weight:600}
.pad button.ghost:hover:not(:disabled){background:var(--surface2);border-color:var(--border);color:var(--text)}
.hid{position:fixed;opacity:0;width:1px;height:1px;pointer-events:none;left:-99px}

/* PSK mode form */
.inp-wrap{position:relative;display:flex;align-items:center;margin-bottom:10px}
.inp-wrap input{width:100%;height:48px;border-radius:13px;border:1px solid var(--border);background:var(--surface2);color:var(--text);padding:0 46px 0 14px;font-size:1rem;font-family:'JetBrains Mono',ui-monospace,SFMono-Regular,Menlo,monospace;letter-spacing:.05em;text-align:center;outline:none;transition:border-color .15s}
.inp-wrap input:focus{border-color:var(--accent)}
.eye{position:absolute;right:7px;width:34px;height:34px;border:none;border-radius:8px;background:transparent;color:var(--text2);cursor:pointer;display:flex;align-items:center;justify-content:center}
.eye:hover,.eye:active{color:var(--accent);background:var(--dim)}
.card.shake .inp-wrap input{border-color:var(--danger);animation:shake .4s}
.submit-btn{width:100%;height:48px;border-radius:13px;border:none;background:var(--accent);color:var(--on-accent);font-size:.98rem;font-weight:800;cursor:pointer;transition:opacity .15s,transform .1s}
.submit-btn:active:not(:disabled){transform:scale(.97)}
.submit-btn:disabled{opacity:.5;cursor:not-allowed}
[hidden]{display:none!important}
</style>
<script>
(function(){
  try{
    var raw=localStorage.getItem('fv_pf');
    if(!raw)return;
    var p=JSON.parse(raw),r=document.documentElement;
    var sysLight=window.matchMedia&&window.matchMedia('(prefers-color-scheme: light)').matches;
    var isLight=(p.theme==='light')||(p.theme==='system'&&sysLight);
    if(isLight){
      r.style.setProperty('--bg','#F0F2F5');
      r.style.setProperty('--surface','#FFFFFF');
      r.style.setProperty('--surface2','#EAECEF');
      r.style.setProperty('--border','#D0D7DE');
      r.style.setProperty('--text','#1F2328');
      r.style.setProperty('--text2','#656D76');
      var m=document.getElementById('tc-meta');if(m)m.content='#FFFFFF';
    }else if(p.black){
      r.style.setProperty('--bg','#000000');
      r.style.setProperty('--surface','#0A0C10');
      r.style.setProperty('--surface2','#14171D');
      r.style.setProperty('--border','#242933');
      var m=document.getElementById('tc-meta');if(m)m.content='#000000';
    }
    if(p.accent&&/^#[0-9a-fA-F]{6}$/.test(p.accent)){
      var hx=p.accent,n=parseInt(hx.slice(1),16),rr=n>>16,gg=(n>>8)&255,bb=n&255;
      var lum=(0.299*rr+0.587*gg+0.114*bb)/255;
      r.style.setProperty('--accent',hx);
      r.style.setProperty('--dim','rgba('+rr+','+gg+','+bb+',.16)');
      r.style.setProperty('--glow1','rgba('+rr+','+gg+','+bb+',.18)');
      r.style.setProperty('--glow2','rgba('+rr+','+gg+','+bb+',.08)');
      r.style.setProperty('--on-accent',lum>0.55?'#0A0A0A':'#FFFFFF');
    }
  }catch(e){}
})();
</script>
</head>
<body data-mode="__AUTH_MODE__" data-pin-len="__PIN_LEN__">
<main class="card" id="card">
  <div class="logo"><svg id="lock-svg" width="28" height="28" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><rect x="4" y="10" width="16" height="11" rx="3"/><path d="M8 10V7a4 4 0 0 1 8 0v3"/><circle cx="12" cy="15.5" r="1.2" fill="currentColor"/></svg></div>
  <h1>FileVault</h1>
  <p class="sub" id="sub">Enter the PIN shown in your terminal.</p>

  <!-- PIN mode (matches uploaded login.html) -->
  <div id="pin-ui" hidden>
    <div class="dots" id="dots"></div>
    <div class="msg" id="msg"></div>
    <div class="pad" id="pad">
      <button type="button" data-k="1">1</button><button type="button" data-k="2">2</button><button type="button" data-k="3">3</button>
      <button type="button" data-k="4">4</button><button type="button" data-k="5">5</button><button type="button" data-k="6">6</button>
      <button type="button" data-k="7">7</button><button type="button" data-k="8">8</button><button type="button" data-k="9">9</button>
      <button type="button" class="ghost" data-k="clear">Clear</button><button type="button" data-k="0">0</button><button type="button" class="ghost" data-k="back" aria-label="Backspace">⌫</button>
    </div>
  </div>

  <!-- PSK mode (normal password form, no keypad) -->
  <form id="psk-ui" autocomplete="off" hidden>
    <div class="inp-wrap">
      <input id="psk" type="password" autocomplete="current-password" placeholder="Password" autofocus required>
      <button type="button" class="eye" id="eye" title="Show/hide password" aria-label="Show or hide password">
        <svg id="eye-ico" width="19" height="19" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M2 12s3.5-7 10-7 10 7 10 7-3.5 7-10 7S2 12 2 12Z"/><circle cx="12" cy="12" r="3"/></svg>
      </button>
    </div>
    <div class="msg" id="psk-msg"></div>
    <button type="submit" class="submit-btn" id="btn-go">Unlock</button>
  </form>
</main>
<script>
(function(){
  var mode=document.body.dataset.mode==='pin'?'pin':'psk';
  var pinLen=parseInt(document.body.dataset.pinLen||'0',10)||0;
  var card=document.getElementById('card'),
      sub=document.getElementById('sub'),
      lockSvg=document.getElementById('lock-svg'),
      pinUI=document.getElementById('pin-ui'),
      pskUI=document.getElementById('psk-ui'),
      busy=false,lock=0,tmr=null;
  var SVG_UNLOCK='<rect x="4" y="10" width="16" height="11" rx="3"/><path d="M8 10V7a4 4 0 0 1 7.6-1.7"/><circle cx="12" cy="15.5" r="1.2" fill="currentColor"/>';
  var SVG_EYE='<path d="M2 12s3.5-7 10-7 10 7 10 7-3.5 7-10 7S2 12 2 12Z"/><circle cx="12" cy="12" r="3"/>';
  var SVG_OFF='<path d="M17.94 17.94A10.94 10.94 0 0 1 12 19c-6.5 0-10-7-10-7a18.4 18.4 0 0 1 5.06-5.94M9.9 4.24A9.12 9.12 0 0 1 12 4c6.5 0 10 7 10 7a18.5 18.5 0 0 1-2.16 3.19m-6.72-1.07a3 3 0 1 1-4.24-4.24"/><line x1="2" y1="2" x2="22" y2="22"/>';

  function shake(){card.classList.remove('shake');void card.offsetWidth;card.classList.add('shake')}
  function unlockOk(m){card.classList.remove('shake');card.classList.add('ok');lockSvg.innerHTML=SVG_UNLOCK;m.className='msg ok';m.textContent='Unlocked';setTimeout(function(){location.replace('/')},200)}
  function postLogin(secret,cb){
    return fetch('/api/login',{method:'POST',credentials:'same-origin',headers:{'Content-Type':'application/json','X-FV':'1'},body:JSON.stringify({pin:secret})})
      .then(function(r){return r.json().then(function(j){return{s:r.status,j:j}})})
      .then(cb);
  }

  if(mode==='pin'){
    sub.textContent='Enter the '+pinLen+'-digit PIN shown in your terminal.';
    pinUI.hidden=false;pskUI.hidden=true;
    var dotsEl=document.getElementById('dots'),
        msg=document.getElementById('msg'),
        pad=document.getElementById('pad'),
        val='';
    if(pinLen>8)dotsEl.classList.add('compact');
    var ds=[];
    for(var i=0;i<pinLen;i++){var el=document.createElement('i');dotsEl.appendChild(el);ds.push(el)}
    function paint(){for(var i=0;i<ds.length;i++)ds[i].classList.toggle('on',i<val.length)}
    function setB(b){busy=b;pad.querySelectorAll('button').forEach(function(x){x.disabled=b})}
    function cd(s){
      lock=s;clearInterval(tmr);
      function tick(){if(lock<=0){clearInterval(tmr);msg.className='msg';msg.textContent='';setB(false);return}msg.className='msg';msg.textContent='Too many attempts. Try again in '+lock+'s';lock--}
      setB(true);tick();tmr=setInterval(tick,1000);
    }
    function check(){
      if(busy||!val)return;
      setB(true);msg.className='msg muted';msg.textContent='Checking...';
      postLogin(val,function(x){
        if(x.s===200&&x.j.ok){unlockOk(msg);return}
        shake();
        if(x.s===429&&x.j.retry){val='';paint();cd(x.j.retry);return}
        msg.className='msg';msg.textContent=x.j.error||'Incorrect PIN';
        setTimeout(function(){val='';paint();setB(false)},340);
      }).catch(function(){val='';paint();setB(false);msg.className='msg';msg.textContent='Connection lost. Try again.'});
    }
    function key(k){
      if(busy||lock>0)return;
      if(k==='clear'){val='';msg.textContent='';card.classList.remove('shake');paint()}
      else if(k==='back'){if(val.length){val=val.slice(0,-1);msg.textContent='';card.classList.remove('shake');paint()}}
      else if(/^[0-9]$/.test(k)){if(val.length>=pinLen)return;val+=k;msg.textContent='';card.classList.remove('shake');paint();if(val.length===pinLen)check()}
    }
    pad.addEventListener('click',function(e){var b=e.target.closest('button');if(b)key(b.dataset.k)});
    document.addEventListener('keydown',function(e){
      if(e.ctrlKey||e.metaKey||e.altKey)return;
      if(/^[0-9]$/.test(e.key)){e.preventDefault();key(e.key)}
      else if(e.key==='Backspace'){e.preventDefault();key('back')}
      else if(e.key==='Escape'||e.key==='Delete'){e.preventDefault();key('clear')}
    });
  }else{
    sub.textContent='Enter the password shown in your terminal.';
    pinUI.hidden=true;pskUI.hidden=false;
    var inp=document.getElementById('psk'),
        pmsg=document.getElementById('psk-msg'),
        btn=document.getElementById('btn-go'),
        eye=document.getElementById('eye'),
        eyeIco=document.getElementById('eye-ico');
    function setP(b){busy=b;btn.disabled=b;inp.disabled=b}
    function pcd(s){
      lock=s;clearInterval(tmr);
      function tick(){if(lock<=0){clearInterval(tmr);pmsg.className='msg';pmsg.textContent='';setP(false);inp.focus();return}pmsg.className='msg';pmsg.textContent='Too many attempts. Try again in '+lock+'s';lock--}
      setP(true);tick();tmr=setInterval(tick,1000);
    }
    eye.addEventListener('click',function(){var show=inp.type==='password';inp.type=show?'text':'password';eyeIco.innerHTML=show?SVG_OFF:SVG_EYE;inp.focus()});
    pskUI.addEventListener('submit',function(e){
      e.preventDefault();if(busy)return;
      var pw=inp.value;if(!pw){pmsg.className='msg';pmsg.textContent='Enter your password';return}
      setP(true);pmsg.className='msg muted';pmsg.textContent='Checking...';
      postLogin(pw,function(x){
        if(x.s===200&&x.j.ok){unlockOk(pmsg);return}
        setP(false);shake();
        if(x.s===429&&x.j.retry){pcd(x.j.retry);return}
        pmsg.className='msg';pmsg.textContent=x.j.error||'Incorrect password';inp.select();
      }).catch(function(){setP(false);pmsg.className='msg';pmsg.textContent='Connection lost. Try again.'});
    });
  }
})();
</script>
</body>
</html>"""


def render_login_html():
    mode = auth_mode()
    pin_len = len(PIN) if mode == "pin" else 0
    return LOGIN_HTML.replace("__AUTH_MODE__", mode).replace("__PIN_LEN__", str(pin_len))


ROUTES = {"GET": {}, "POST": {}}


def route(method, path):
    def deco(fn):
        ROUTES[method][path] = fn
        return fn
    return deco


def private_ip_literal(host):
    m = re.match(r"^(\d{1,3})\.(\d{1,3})\.(\d{1,3})\.(\d{1,3}):(\d+)$", host)
    if not m or int(m.group(5)) != PORT:
        return False
    a, b = int(m.group(1)), int(m.group(2))
    return a in (10, 127) or (a == 172 and 16 <= b <= 31) or (a == 192 and b == 168) or (a == 169 and b == 254) or (a == 100 and 64 <= b <= 127)


def content_disposition(kind, name):
    ascii_name = re.sub(r'[^\x20-\x7e]|["\\]', "_", name) or "file"
    return "%s; filename=\"%s\"; filename*=UTF-8''%s" % (kind, ascii_name, quote(name, safe=""))


def as_list(v, what="paths"):
    if not isinstance(v, list) or not all(isinstance(x, str) for x in v):
        raise ApiError("'%s' must be a list of strings" % what)
    return v


class Handler(BaseHTTPRequestHandler):
    server_version = "FileVault"
    sys_version = ""
    protocol_version = "HTTP/1.0"
    timeout = 120

    def log_message(self, fmt, *args):
        pass

    # -- responses --
    def _hdrs(self, status, ctype, length=None, extra=None, cache="no-store"):
        self._started = True
        self.send_response(status)
        self.send_header("Content-Type", ctype)
        if length is not None:
            self.send_header("Content-Length", str(length))
        self.send_header("Cache-Control", cache)
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("X-Frame-Options", "DENY")
        self.send_header("Referrer-Policy", "no-referrer")
        for k, v in (extra or {}).items():
            self.send_header(k, v)
        self.end_headers()

    def send_json(self, obj, status=200, extra=None):
        try:
            body = json.dumps(obj, ensure_ascii=False).encode("utf-8")
        except UnicodeEncodeError:  # file names with undecodable bytes: keep them exact as \udcXX escapes
            body = json.dumps(obj, ensure_ascii=True).encode("ascii")
        self._hdrs(status, "application/json; charset=utf-8", len(body), extra)
        self.wfile.write(body)

    def read_json(self):
        n = int(self.headers.get("Content-Length") or 0)
        if n > MAX_JSON:
            raise ApiError("Request too large", 413)
        raw = self.rfile.read(n) if n else b""
        try:
            j = json.loads(raw.decode("utf-8") or "{}")
        except Exception:
            raise ApiError("Invalid JSON body")
        if not isinstance(j, dict):
            raise ApiError("JSON object expected")
        return j

    # -- security --
    def token(self):
        c = self.headers.get("Cookie")
        if not c:
            return ""
        try:
            sc = SimpleCookie()
            sc.load(c)
        except Exception:
            return ""
        m = sc.get(SESSION_COOKIE)
        return m.value if m else ""

    def session_ok(self):
        t = self.token()
        return bool(t and Sessions.valid(t))

    def check_host(self):
        """DNS-rebinding / CSRF defense: only our own addresses, same-origin requests."""
        host = self.headers.get("Host", "")
        allowed = {"127.0.0.1:%d" % PORT, "localhost:%d" % PORT}
        if LAN_IP:
            allowed.add("%s:%d" % (LAN_IP, PORT))
        if host not in allowed and not private_ip_literal(host):
            raise ApiError("Forbidden host", 403)
        origin = self.headers.get("Origin")
        if origin and urlparse(origin).netloc != host:
            raise ApiError("Forbidden origin", 403)

    def cx(self):
        h = self.headers
        return Cx(auto=h.get("X-FV-Auto", "1") != "0", ovl=h.get("X-FV-Ovl", "1") != "0")

    def body(self):
        return self.read_json()

    # -- dispatch --
    def _guarded(self, fn):
        self._started = False
        try:
            fn()
        except ApiError as e:
            if not self._started:
                self.send_json({"ok": False, "error": e.msg}, e.status)
        except QUIET:
            pass
        except Exception as e:
            dbg(traceback.format_exc())
            if not self._started:
                try:
                    self.send_json({"ok": False, "error": "Internal error: %s" % e}, 500)
                except QUIET:
                    pass

    def do_GET(self):
        self._guarded(lambda: self._route("GET"))

    def do_POST(self):
        self._guarded(lambda: self._route("POST"))

    def do_HEAD(self):
        self._guarded(lambda: self.send_json({"ok": False, "error": "HEAD not supported"}, 405))

    def _route(self, method):
        u = urlparse(self.path)
        self.q = {k: v[0] for k, v in parse_qs(u.query, keep_blank_values=True, errors=SE).items()}
        path = u.path
        self.check_host()
        if method == "GET" and path == "/api/ping":
            self.send_json({"ok": True, "ts": time.time()})
            return
        if method == "GET" and path == "/api/live.css":
            css = _build_addon_live_css().encode("utf-8")
            self._hdrs(200, "text/css; charset=utf-8", len(css), {"Cache-Control": "no-store"})
            self.wfile.write(css)
            return
        if method == "GET" and path.startswith("/api/icon/"):
            _init_suite_modules()
            key = os.path.basename(path[len("/api/icon/"):]).split(".")[0]
            data, mime = _suite_icons.get_icon_svg(key, _MOD_ICONS, _suite_db.get_custom_icons())
            self._hdrs(200, mime, len(data), {"Cache-Control": "no-cache"})
            self.wfile.write(data)
            return
        if method == "GET" and path == "/static/style.css":
            if _serve_mod_static(self, "style.css", "text/css; charset=utf-8"):
                return
        if method == "GET" and path == "/static/addons.js":
            if self.session_ok() and _serve_mod_static(self, "addons.js", "application/javascript; charset=utf-8"):
                return
            raise ApiError("Not logged in", 401)
        if method == "GET" and path == "/static/app.js":
            if self.session_ok() and _serve_mod_static(self, "app.js", "application/javascript; charset=utf-8"):
                return
            raise ApiError("Not logged in", 401)
        if method == "GET" and path in ("/", "/index.html"):
            if self.session_ok() and _serve_mod_static(self, "index.html", "text/html; charset=utf-8"):
                return
            body = (APP_HTML if self.session_ok() else render_login_html()).encode("utf-8")
            self._hdrs(200, "text/html; charset=utf-8", len(body), {
                "Content-Security-Policy": CSP_PAGE,
                "Cache-Control": "no-store, no-cache, must-revalidate",
                "Pragma": "no-cache",
            })
            self.wfile.write(body)
            return
        if method == "GET" and path == "/favicon.ico":
            self._hdrs(204, "image/x-icon", 0)
            return
        if method == "POST" and self.headers.get("X-FV") != "1":
            raise ApiError("Forbidden", 403)
        if method == "POST" and path == "/api/login":
            return self.r_login()
        if not path.startswith("/api/"):
            raise ApiError("Not found", 404)
        if not self.session_ok():
            raise ApiError("Not logged in", 401)
        self.sid = self.token()
        fn = ROUTES[method].get(path)
        dyn_m = None
        if fn is None:
            m_u = re.match(r"^/api/users/(\d+)/(roots|info|start|stop|switch|remove)$", path)
            if m_u and ((method == "GET" and m_u.group(2) in ("roots", "info")) or (method == "POST" and m_u.group(2) in ("start", "stop", "switch", "remove"))):
                dyn_m = (m_u.group(1), m_u.group(2))
        if fn is None and dyn_m is None:
            raise ApiError("Not found", 404)
        out = fn(self) if fn is not None else r_users_dynamic(self, dyn_m[0], dyn_m[1])
        if out is not None:
            self.send_json(out)

    def r_login(self):
        ip = self.client_address[0]
        wait = Limiter.locked(ip)
        if wait:
            self.send_json({"ok": False, "error": "Too many attempts. Try again in %ds." % wait, "retry": wait}, 429)
            return
        j = self.read_json()
        pin = str(j.get("pin", ""))
        if secrets.compare_digest(pin.encode("utf-8"), PIN.encode("utf-8")):
            Limiter.ok(ip)
            tok = Sessions.new()
            dv_act("auth", "Signed in", ip, True)
            self.send_json({"ok": True}, 200, {
                "Set-Cookie": "%s=%s; Path=/; Max-Age=%d; HttpOnly; SameSite=Strict" % (SESSION_COOKIE, tok, SESSION_TTL)})
        else:
            time.sleep(Limiter.fail(ip))
            self.send_json({"ok": False, "error": "Incorrect PIN" if auth_mode() == "pin" else "Incorrect password"}, 401)

    # -- streaming helpers --
    def stream_begin(self):
        if not STREAM_SEM.acquire(blocking=False):
            raise ApiError("Too many active transfers, try again in a moment", 503)
        self.connection.settimeout(300)

    def stream_end(self):
        STREAM_SEM.release()


class Server(ThreadingHTTPServer):
    daemon_threads = True
    allow_reuse_address = True
    request_queue_size = 64

    def server_bind(self):
        self.socket.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        if hasattr(socket, "SO_REUSEPORT"):
            try:
                self.socket.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEPORT, 1)
            except OSError:
                pass
        super().server_bind()

    def handle_error(self, request, client_address):
        et = sys.exc_info()[0]
        if et is not None and issubclass(et, QUIET):
            return
        dbg(traceback.format_exc())


def bind_server(port=None, local=False):
    host = "127.0.0.1" if local else "0.0.0.0"
    if port:
        try:
            return Server((host, port), Handler), port
        except OSError as e:
            raise SystemExit("Cannot listen on port %d: %s" % (port, e))
    for _ in range(300):
        p = random.randint(10000, 65000)
        probe = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        try:
            probe.bind((host, p))
        except OSError:
            continue
        finally:
            probe.close()
        try:
            return Server((host, p), Handler), p
        except OSError:
            continue
    raise SystemExit("Could not find a free port")


# --- API routes (L2: validate input -> call engine -> shape the JSON) ---

_props = {}


def android_props():
    if "v" not in _props:
        d = {}
        try:
            out = subprocess.run(["getprop"], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                                 timeout=10).stdout.decode("utf-8", SE)
            d = {m.group(1): m.group(2) for m in re.finditer(r"^\[([^\]]+)\]: \[(.*)\]$", out, re.M)}
        except (OSError, subprocess.SubprocessError):
            pass
        _props["v"] = d
    return _props["v"]


def storage_stats():
    for p in ("/sdcard", "/storage/emulated/0", os.path.expanduser("~"), "/"):
        try:
            u = shutil.disk_usage(p)
        except OSError:
            continue
        gb = 1024.0 ** 3
        return {"path": p, "total_gb": round(u.total / gb, 1), "free_gb": round(u.free / gb, 1),
                "used_gb": round((u.total - u.free) / gb, 1), "percent": round((u.total - u.free) * 100.0 / max(u.total, 1))}
    return {"path": "/", "total_gb": 0, "free_gb": 0, "used_gb": 0, "percent": 0}


def api_info():
    p = android_props()
    su = find_su()
    return {"ok": True, "version": VERSION, "root": bool(su),
            "root_text": "Root access granted (%s)" % su if su else "No root: su not found or access was denied",
            "device": {"manufacturer": p.get("ro.product.manufacturer") or platform.system(),
                       "model": p.get("ro.product.model") or platform.node() or "device",
                       "android": p.get("ro.build.version.release") or platform.release().split("-")[0],
                       "sdk": p.get("ro.build.version.sdk") or "", "arch": p.get("ro.product.cpu.abi") or platform.machine()},
            "storage": storage_stats(), "ip": LAN_IP or "", "port": PORT}


def field(b, key, kind=str):
    v = b.get(key)
    if kind is str and not isinstance(v, str):
        raise ApiError("Missing '%s'" % key)
    return v


def noted(d, cx):
    d["notes"] = cx.notes
    return d


@route("GET", "/api/info")
def r_info(h):
    return api_info()


@route("GET", "/api/caps")
def r_caps(h):
    return api_caps()


@route("GET", "/api/list")
def r_list(h):
    return api_list(h.q.get("path") or "/sdcard")


@route("GET", "/api/search")
def r_search(h):
    return api_search(h.q.get("base") or "/sdcard", h.q.get("q") or "", Sessions.search_token(h.sid))


@route("POST", "/api/mkdir")
def r_mkdir(h):
    b, cx = h.body(), h.cx()
    d = field(b, "dir")
    res = noted(api_mkdir(cx, d, field(b, "name")), cx)
    return _attach_archive_sync(res, [d])


@route("POST", "/api/touch")
def r_touch(h):
    b, cx = h.body(), h.cx()
    d = field(b, "dir")
    res = noted(api_touch(cx, d, field(b, "name")), cx)
    return _attach_archive_sync(res, [d])


@route("POST", "/api/rename")
def r_rename(h):
    b, cx = h.body(), h.cx()
    p = field(b, "path")
    res = noted(api_rename(cx, p, field(b, "new_name")), cx)
    return _attach_archive_sync(res, [p])


@route("POST", "/api/duplicate")
def r_duplicate(h):
    b, cx = h.body(), h.cx()
    p = field(b, "path")
    res = noted(api_duplicate(cx, p), cx)
    return _attach_archive_sync(res, [p])


def transfer_route(h, move):
    b, cx = h.body(), h.cx()
    cx.keep = b.get("keep", True) is not False
    paths, dest = as_list(b.get("paths")), field(b, "dest")
    if not paths:
        raise ApiError("Nothing selected")

    def run(job):
        cx.job = job
        res = transfer_many(cx, paths, dest, move)
        sync_targets = [dest] + (paths if move else [])
        return _attach_archive_sync(res, sync_targets)

    return run_job("move" if move else "copy", h.sid, run)


@route("POST", "/api/copy")
def r_copy(h):
    return transfer_route(h, False)


@route("POST", "/api/move")
def r_move(h):
    return transfer_route(h, True)


@route("POST", "/api/delete")
def r_delete(h):
    b, cx = h.body(), h.cx()
    paths = as_list(b.get("paths"))
    res = api_delete(cx, paths, bool(b.get("secure")))
    return _attach_archive_sync(res, paths)


@route("POST", "/api/chmod")
def r_chmod(h):
    b, cx = h.body(), h.cx()
    return api_chmod(cx, field(b, "path"), str(b.get("mode") or ""), bool(b.get("recursive")), str(b.get("owner") or ""))


@route("POST", "/api/chmod_batch")
def r_chmod_batch(h):
    b, cx = h.body(), h.cx()
    return api_chmod_batch(cx, as_list(b.get("paths")), str(b.get("file_mode") or ""), str(b.get("dir_mode") or ""),
                           str(b.get("owner") or ""), bool(b.get("recursive")))


@route("GET", "/api/mounts")
def r_mounts(h):
    cx = h.cx()
    return {"ok": True, "root": have_root(), "auto": cx.auto, "overlay": cx.ovl, "mounts": mounts_view(archive_mount_rows())}


@route("POST", "/api/remount")
def r_remount(h):
    b, cx = h.body(), h.cx()
    note = api_remount(cx, field(b, "mp"), bool(b.get("rw")))
    return {"ok": True, "note": note, "notes": cx.notes}


@route("GET", "/api/read")
def r_read(h):
    return api_read(h.q.get("path") or "")


@route("POST", "/api/save")
def r_save(h):
    b, cx = h.body(), h.cx()
    p = field(b, "path")
    res = api_save(cx, p, b.get("content") if isinstance(b.get("content"), str) else "", str(b.get("enc") or "utf-8"))
    return _attach_archive_sync(res, [p])


@route("POST", "/api/zip")
def r_zip(h):
    b, cx = h.body(), h.cx()
    paths, d = as_list(b.get("paths")), str(b.get("dir") or "")

    def run(job):
        cx.job = job
        return api_zip(cx, paths, d)

    return run_job("zip", h.sid, run)


@route("GET", "/api/dl")
def r_dl(h):
    path = clean_path(h.q.get("path") or "")
    ent = follow_entry(entry_any(path))
    if ent is None:
        raise ApiError("File not found: %s" % path, 404)
    if ent["d"]:
        raise ApiError("%s is a folder. Use a folder download." % path)
    size = ent["b"]
    try:
        rng = parse_range(h.headers.get("Range"), size)
    except ApiError as e:
        if e.status == 416:
            return h.send_json({"ok": False, "error": e.msg}, 416, {"Content-Range": "bytes */%d" % size})
        raise
    ctype = guess_type(ent["n"])
    inline = h.q.get("inline") == "1" and ctype.split("/")[0] in ("image", "video", "audio") and "svg" not in ctype
    extra = {"Accept-Ranges": "bytes", "Content-Security-Policy": CSP_FILE,
             "Content-Disposition": content_disposition("inline" if inline else "attachment", ent["n"])}
    start, length, status = 0, size, 200
    if rng:
        start, length, status = rng[0], rng[1] - rng[0] + 1, 206
        extra["Content-Range"] = "bytes %d-%d/%d" % (rng[0], rng[1], size)
    h.stream_begin()
    try:
        h._hdrs(status, ctype, length, extra)
        if length > 0:
            for b in file_chunks(path, start, length):
                h.wfile.write(b)
    finally:
        h.stream_end()


@route("POST", "/api/dlprep")
def r_dlprep(h):
    return dl_prepare(h.sid, as_list(h.body().get("paths")))


@route("GET", "/api/dltar")
def r_dltar(h):
    v = dl_take(h.sid, h.q.get("t") or "")
    if not ARCHIVE_SEM.acquire(blocking=False):
        raise ApiError("Too many folder downloads running, try again in a moment", 503)
    h.connection.settimeout(300)
    try:
        h._hdrs(200, "application/x-tar", None, {
            "Content-Disposition": content_disposition("attachment", v["name"]),
            "Content-Security-Policy": CSP_FILE,
            "Cache-Control": "no-store",
        })
        with tarfile.open(fileobj=SockStream(h.wfile), mode="w|") as tf:
            tar_items(tf, v["paths"])
    except QUIET:
        pass
    finally:
        ARCHIVE_SEM.release()


@route("GET", "/api/dlzip")
def r_dlzip(h):
    return r_dltar(h)


@route("POST", "/api/upload")
def r_upload(h):
    n = h.headers.get("Content-Length")
    return upload_stream(h.cx(), h.q.get("dir") or "", h.q.get("name") or "", h.rfile, int(n) if n and n.isdigit() else None)


@route("GET", "/api/thumb")
def r_thumb(h):
    r = thumb_bytes(clean_path(h.q.get("path") or ""), h.q.get("w"))
    if r is None:
        return h._hdrs(204, "image/jpeg", 0)
    h._hdrs(200, r[1], len(r[0]), {"Content-Security-Policy": CSP_FILE}, cache="private, max-age=86400")
    h.wfile.write(r[0])


@route("POST", "/api/thumbs/clear")
def r_thumbs_clear(h):
    return {"ok": True, "removed": clear_thumbs()}


@route("GET", "/api/appicon")
def r_appicon(h):
    def num(v):
        return int(v) if v and v.isdigit() else None
    res = app_icon(h.q.get("path") or "", h.q.get("k") == "d", num(h.q.get("m")), num(h.q.get("b")))
    if res is None:
        return h._hdrs(204, "image/png", 0, cache="private, max-age=120")
    data, mime, how = res
    h._hdrs(200, mime, len(data), {"Content-Security-Policy": CSP_FILE, "X-Icon-Source": re.sub(r"[^\x20-\x7e]", "?", how)[:200]},
            cache="private, max-age=%d" % (300 if h.q.get("k") == "d" else 86400))  # folder URLs do not change when the app updates
    h.wfile.write(data)


@route("POST", "/api/batch_targets")
def r_batch_targets(h):
    b = h.body()
    return api_batch_targets(str(b.get("base") or "/sdcard"), str(b.get("scope") or "folder"), str(b.get("filter") or "all"),
                             str(b.get("ext") or ""))


@route("POST", "/api/batch_content")
def r_batch_content(h):
    b, cx = h.body(), h.cx()
    return api_batch_content(cx, as_list(b.get("paths")), str(b.get("mode") or ""), str(b.get("text") or ""),
                             str(b.get("replace") or ""), str(b.get("pos") or "append"), bool(b.get("dry")))


@route("POST", "/api/apkinfo")
def r_apkinfo(h):
    return api_apkinfo(as_list(h.body().get("paths")))


@route("GET", "/api/scan")
def r_scan(h):
    return api_scan(h.q.get("root") or "/sdcard", h.q.get("kind") or "", h.q.get("scope") or "2")


@route("POST", "/api/photos")
def r_photos(h):
    return api_photos(h.cx(), h.sid, h.body())


@route("POST", "/api/audio")
def r_audio(h):
    return api_audio(h.cx(), h.sid, h.body())


@route("POST", "/api/convert")
def r_convert(h):
    return api_convert(h.cx(), h.sid, h.body())


@route("GET", "/api/apk/state")
def r_apk_state(h):
    return api_apk_state()


@route("POST", "/api/apk/install")
def r_apk_install(h):
    b, cx = h.body(), h.cx()
    paths = [clean_path(p) for p in as_list(b.get("paths"))]
    inst = str(b.get("inst") or "com.android.vending").strip()
    user = str(b.get("user") or "0")
    if not re.match(r"^[A-Za-z0-9_.]+$", inst):
        raise ApiError("Installer must be a package name such as com.android.vending")
    if user not in ("0", "all", "current"):
        raise ApiError("User must be 0, all or current")
    bad = [p for p in paths if ext_of(p) not in INSTALLABLE]
    if not paths or bad:
        raise ApiError("Select .apk, .apks, .apkm, .xapk or .xpk files" + (" (not %s)" % base_of(bad[0]) if bad else ""))
    need_root()
    opts = {"all": bool(b.get("all")), "grant": bool(b.get("grant")), "unin": bool(b.get("unin")), "user": user, "inst": inst}

    def run(job):
        cx.job = job
        return apk_install_job(cx, job, paths, opts)

    return {"ok": True, "job": Jobs.start("apk", h.sid, run).id}


@route("GET", "/api/job")
def r_job(h):
    return Jobs.get(h.q.get("id") or "", h.sid).public()


@route("POST", "/api/job_cancel")
def r_job_cancel(h):
    j = Jobs.get(str(h.body().get("id") or ""), h.sid)
    j.cancel.set()
    j.kill()
    return {"ok": True}


@route("GET", "/api/afs/verify")
def r_afs_verify(h):
    return api_afs_verify(h.q.get("path") or "", h.q.get("tree") == "1")



# ===== 12b. PHONE.HTML UPGRADE: HISTORY, SERVE/UPLOAD/EXTRACT, DEVICE SUITE =====

_ACT_LOCK = threading.Lock()
_ACT_BUF = []
_ACT_SEQ = 0
_HIST_LOCK = threading.Lock()
_DV_CPU_PREV = None
_DV_EXPORT_LOCK = threading.Lock()
_DV_EXPORTS = {}
_DV_LABEL_CACHE = {}
_DV_CRITICAL_PKGS = frozenset({
    "android",
    "com.android.systemui",
    "com.android.settings",
    "com.android.phone",
    "com.android.shell",
    "com.android.providers.settings",
    "com.android.packageinstaller",
    "com.google.android.packageinstaller",
    "com.android.permissioncontroller",
    "com.google.android.permissioncontroller",
    "com.termux",
})
_DV_START_TS = time.time()


def dv_act(kind, msg, ip="", ok=True):
    global _ACT_SEQ
    try:
        with _ACT_LOCK:
            _ACT_SEQ += 1
            _ACT_BUF.append({
                "id": _ACT_SEQ,
                "ts": time.time(),
                "kind": str(kind or "event")[:24],
                "msg": str(msg or "")[:300],
                "ip": str(ip or "")[:64],
                "ok": bool(ok),
            })
            if len(_ACT_BUF) > 200:
                del _ACT_BUF[:-200]
    except Exception:
        pass


def _dv_is_android():
    return os.path.exists("/system/bin/pm") or os.path.exists("/system/build.prop")


def _dv_lan_ip():
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        try:
            s.connect(("8.8.8.8", 80))
            return s.getsockname()[0]
        finally:
            s.close()
    except Exception:
        return "127.0.0.1"


def _dv_getprop(name, default=""):
    if not _dv_is_android():
        return default
    rc, out, _ = rsh_text("getprop %s" % shlex.quote(name), timeout=5)
    return out.strip() if rc == 0 and out.strip() else default


def _dv_hist_path():
    return os.path.join(app_dir("history"), "history.json")


def _dv_hist_load():
    p = _dv_hist_path()
    try:
        with open(p, "r", encoding="utf-8") as f:
            d = json.load(f)
            return d if isinstance(d, list) else []
    except Exception:
        return []


def _dv_hist_save(items):
    p = _dv_hist_path()
    os.makedirs(os.path.dirname(p), exist_ok=True)
    tmp = p + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(items[:500], f, ensure_ascii=False)
    os.replace(tmp, p)


def _dv_safe_int(v, default=0):
    try:
        return int(v)
    except Exception:
        return default


def _dv_valid_pkg(pkg):
    p = str(pkg or "").strip()
    return bool(re.match(r"^(android|[A-Za-z][A-Za-z0-9_]*(\.[A-Za-z0-9_]+)+)$", p))


def _dv_human_users_linux():
    users = []
    try:
        with open("/etc/passwd", "r", encoding="utf-8", errors="replace") as f:
            for line in f:
                parts = line.strip().split(":")
                if len(parts) < 7:
                    continue
                name, uid = parts[0], _dv_safe_int(parts[2], -1)
                if uid == 0 or (1000 <= uid < 65000):
                    users.append({
                        "id": uid,
                        "name": name,
                        "running": uid == os.geteuid(),
                        "current": uid == os.geteuid(),
                        "flags": ["system"] if uid == 0 else ["user"],
                        "procs": 0,
                        "home": parts[5],
                    })
    except Exception:
        pass
    if not users:
        users.append({
            "id": os.geteuid(),
            "name": os.environ.get("USER") or "user",
            "running": True,
            "current": True,
            "flags": [],
            "procs": 0,
            "home": os.path.expanduser("~"),
        })
    return users


def _dv_android_users():
    rc, out, _ = rsh_text("pm list users", timeout=10)
    if rc != 0 or not out.strip():
        return []
    cur = 0
    rc_c, out_c, _ = rsh_text("am get-current-user", timeout=5)
    if rc_c == 0 and out_c.strip().isdigit():
        cur = int(out_c.strip())
    users = []
    rx = re.compile(r"UserInfo\{(\d+):([^:]*):([0-9a-fA-F]+)\}(.*)")
    for line in out.splitlines():
        m = rx.search(line)
        if not m:
            continue
        uid = int(m.group(1))
        name = m.group(2).strip() or ("User %d" % uid)
        flags_hex = int(m.group(3), 16)
        rest = m.group(4).lower()
        flags = []
        if flags_hex & 0x1:
            flags.append("primary")
        if flags_hex & 0x2:
            flags.append("admin")
        if flags_hex & 0x4:
            flags.append("guest")
        if flags_hex & 0x20:
            flags.append("managed")
        if flags_hex & 0x400:
            flags.append("profile")
        running = "running" in rest or uid == cur
        users.append({
            "id": uid,
            "name": name,
            "running": running,
            "current": uid == cur,
            "flags": flags,
            "procs": 0,
        })
    return users


def _dv_list_users():
    if _dv_is_android():
        us = _dv_android_users()
        if us:
            max_u = 0
            rc, out, _ = rsh_text("pm get-max-users", timeout=5)
            if rc == 0:
                m = re.search(r"(\d+)", out)
                if m:
                    max_u = int(m.group(1))
            return us, max_u
    return _dv_human_users_linux(), 0


def _dv_user_roots(uid):
    roots = []
    if _dv_is_android():
        cands = [
            ("Internal storage", "/storage/emulated/%d" % uid),
            ("User data", "/data/user/%d" % uid),
            ("DE data", "/data/user_de/%d" % uid),
        ]
        for label, p in cands:
            roots.append({"label": label, "path": p, "exists": os.path.exists(p)})
    else:
        for u in _dv_human_users_linux():
            if u["id"] == uid and u.get("home"):
                hp = u["home"]
                roots.append({"label": "Home", "path": hp, "exists": os.path.exists(hp)})
                break
        if not roots:
            hp = os.path.expanduser("~")
            roots.append({"label": "Home", "path": hp, "exists": os.path.exists(hp)})
    return roots


def _dv_read_proc_file(path):
    try:
        with open(path, "r", encoding="utf-8") as f:
            data = f.read()
        if data:
            return data
    except Exception:
        pass
    if have_root():
        try:
            rc, out, _ = rsh_text(f"cat {shlex.quote(path)}", timeout=5)
            if rc == 0 and out:
                return out
        except Exception:
            pass
    return ""


def _dv_sample_cpu_raw():
    data = _dv_read_proc_file("/proc/stat")
    if not data:
        return None
    for line in data.splitlines():
        parts = line.split()
        if parts and parts[0] == "cpu" and len(parts) >= 5:
            nums = [int(x) for x in parts[1:] if x.isdigit()]
            if len(nums) >= 4:
                idle = nums[3] + (nums[4] if len(nums) > 4 else 0)
                return (sum(nums), idle)
    return None


def _dv_read_cpu():
    global _DV_CPU_PREV
    try:
        cur = _dv_sample_cpu_raw()
        if cur is None:
            return None
        prev = _DV_CPU_PREV
        if prev is None:
            _DV_CPU_PREV = cur
            time.sleep(0.12)
            cur2 = _dv_sample_cpu_raw()
            if cur2 is None:
                return None
            prev = cur
            cur = cur2
        _DV_CPU_PREV = cur
        dt = cur[0] - prev[0]
        di = cur[1] - prev[1]
        if dt <= 0:
            return None
        return max(0.0, min(100.0, (dt - di) * 100.0 / dt))
    except Exception:
        return None


def _dv_read_mem():
    try:
        info = {}
        with open("/proc/meminfo", "r", encoding="utf-8") as f:
            for line in f:
                if ":" in line:
                    k, v = line.split(":", 1)
                    nums = v.strip().split()
                    if nums and nums[0].isdigit():
                        info[k] = int(nums[0]) * 1024
        total = info.get("MemTotal", 0)
        avail = info.get("MemAvailable", info.get("MemFree", 0))
        if total > 0:
            return {"total": total, "avail": avail}
    except Exception:
        pass
    return None


def _dv_read_net():
    rx = tx = 0
    try:
        data = _dv_read_proc_file("/proc/net/dev")
        if not data:
            return None
        found = False
        for line in data.splitlines()[2:]:
            if ":" not in line:
                continue
            iface, rest = line.split(":", 1)
            if iface.strip() == "lo":
                continue
            cols = rest.split()
            if len(cols) >= 9 and cols[0].isdigit() and cols[8].isdigit():
                rx += int(cols[0])
                tx += int(cols[8])
                found = True
        return {"rx": rx, "tx": tx} if found else None
    except Exception:
        return None


def _dv_read_battery():
    base = "/sys/class/power_supply"
    try:
        if os.path.isdir(base):
            for name in os.listdir(base):
                p = os.path.join(base, name)
                cap_p = os.path.join(p, "capacity")
                if os.path.isfile(cap_p):
                    pct = _dv_safe_int(open(cap_p, "r").read().strip(), -1)
                    if pct < 0:
                        continue
                    status = ""
                    st_p = os.path.join(p, "status")
                    if os.path.isfile(st_p):
                        status = open(st_p, "r").read().strip()
                    temp = None
                    t_p = os.path.join(p, "temp")
                    if os.path.isfile(t_p):
                        raw_t = _dv_safe_int(open(t_p, "r").read().strip(), 0)
                        temp = raw_t / 10.0 if raw_t > 100 else float(raw_t)
                    return {"pct": pct, "status": status, "temp": temp}
    except Exception:
        pass
    if _dv_is_android():
        rc, out, _ = rsh_text("dumpsys battery", timeout=5)
        if rc == 0 and out:
            lv = re.search(r"level:\s*(\d+)", out)
            if lv:
                st = re.search(r"status:\s*(\d+)", out)
                tp = re.search(r"temperature:\s*(\d+)", out)
                smap = {"2": "Charging", "3": "Discharging", "4": "Not charging", "5": "Full"}
                return {
                    "pct": int(lv.group(1)),
                    "status": smap.get(st.group(1), "") if st else "",
                    "temp": int(tp.group(1)) / 10.0 if tp else None,
                }
    return None


def _dv_read_uptime():
    try:
        with open("/proc/uptime", "r", encoding="utf-8") as f:
            return float(f.read().split()[0])
    except Exception:
        return time.time() - _DV_START_TS


def _dv_running_pkgs():
    if not _dv_is_android():
        return set()
    rc, out, _ = rsh_text("ps -A -o NAME 2>/dev/null || ps -o NAME 2>/dev/null", timeout=8)
    pkgs = set()
    if rc == 0 and out:
        for line in out.splitlines():
            w = line.strip().split(":")[0]
            if _dv_valid_pkg(w):
                pkgs.add(w)
    return pkgs


def _dv_list_apps(uid=0, kind="all", include_all=True, limit=0):
    if not _dv_is_android():
        return []
    uflag = "--user %d" % int(uid)
    def _pm_set(extra=""):
        rc, out, _ = rsh_text("pm list packages %s %s" % (uflag, extra), timeout=20)
        s = set()
        if rc == 0:
            for line in out.splitlines():
                line = line.strip()
                if line.startswith("package:"):
                    p = line[8:].split("=")[-1].strip()
                    if _dv_valid_pkg(p):
                        s.add(p)
        return s
    all_pkgs = _pm_set("")
    sys_pkgs = _pm_set("-s")
    dis_pkgs = _pm_set("-d")
    running = _dv_running_pkgs()
    items = []
    for pkg in sorted(all_pkgs):
        is_sys = pkg in sys_pkgs
        is_dis = pkg in dis_pkgs
        is_run = pkg in running
        if not include_all and is_sys:
            continue
        if kind == "user" and is_sys:
            continue
        if kind == "system" and not is_sys:
            continue
        if kind == "running" and not is_run:
            continue
        if kind == "frozen" and not is_dis:
            continue
        badges = []
        if is_sys:
            badges.append("system")
        if is_dis:
            badges.append("frozen")
        if is_run:
            badges.append("running")
        lbl = _DV_LABEL_CACHE.get(pkg)
        items.append({
            "id": pkg,
            "label": lbl,
            "sub": pkg,
            "icon": "/api/apps/icon?pkg=" + quote(pkg, safe=""),
            "system": is_sys,
            "frozen": is_dis,
            "stopped": not is_run,
            "installed": True,
            "running": is_run,
            "badges": badges,
        })
        if limit > 0 and len(items) >= limit:
            break
    return items


def _dv_apk_paths(pkg, uid=0):
    if not _dv_is_android():
        return []
    rc, out, _ = rsh_text("pm path --user %d %s" % (int(uid), shlex.quote(pkg)), timeout=10)
    if rc != 0 or not out.strip():
        rc, out, _ = rsh_text("pm path %s" % shlex.quote(pkg), timeout=10)
    paths = []
    if rc == 0:
        for line in out.splitlines():
            line = line.strip()
            if line.startswith("package:"):
                paths.append(line[8:].strip())
    return paths


def _dv_app_perms(pkg, uid=0):
    if not _dv_is_android():
        return []
    rc, out, _ = rsh_text("dumpsys package %s" % shlex.quote(pkg), timeout=15)
    if rc != 0 or not out:
        return []
    perms = []
    seen = set()
    in_rt = False
    for line in out.splitlines():
        s = line.strip()
        if s.startswith("runtime permissions:"):
            in_rt = True
            continue
        if in_rt:
            if not s or (not s.startswith("android.permission.") and ":" not in s and not line.startswith(" ")):
                if perms:
                    break
                continue
            m = re.match(r"([A-Za-z0-9_.]+):\s*granted=(true|false)", s)
            if m and m.group(1) not in seen:
                seen.add(m.group(1))
                perms.append({
                    "name": m.group(1),
                    "granted": m.group(2) == "true",
                    "dangerous": True,
                })
    return perms


def _dv_app_action(uid, pkg, action, force=False):
    if not _dv_valid_pkg(pkg):
        raise ApiError("Invalid package name", 400)
    if not _dv_is_android():
        raise ApiError("App management requires an Android device", 400)
    uid = int(uid)
    if pkg in _DV_CRITICAL_PKGS and action in ("uninstall", "disable", "clear") and not force:
        raise ApiError("Critical app: %s" % pkg, 409)
    qp = shlex.quote(pkg)
    if action == "open":
        cmd = "monkey -p %s -c android.intent.category.LAUNCHER 1" % qp
    elif action == "stop":
        cmd = "am force-stop --user %d %s" % (uid, qp)
    elif action == "clear":
        cmd = "pm clear --user %d %s" % (uid, qp)
    elif action == "clearcache":
        cmd = "rm -rf /data/user/%d/%s/cache/* /data/user/%d/%s/code_cache/* /storage/emulated/%d/Android/data/%s/cache/*" % (uid, qp, uid, qp, uid, qp)
    elif action == "enable":
        cmd = "pm enable --user %d %s" % (uid, qp)
    elif action == "disable":
        cmd = "pm disable-user --user %d %s" % (uid, qp)
    elif action == "uninstall":
        cmd = "pm uninstall --user %d %s" % (uid, qp)
    else:
        raise ApiError("Unknown app action: %s" % action, 400)
    rc, out, err = rsh_text(cmd, timeout=30)
    msg = (out or err or "").strip().splitlines()
    last = msg[-1] if msg else ("Done" if rc == 0 else "Failed (exit %d)" % rc)
    if rc != 0:
        raise ApiError(last, 500)
    return last


# --- File / Archive / Upload routes expected by Phone.html ---

@route("GET", "/api/download")
def r_download(h):
    return r_dl(h)


@route("GET", "/api/serve")
def r_serve(h):
    path = clean_path(h.q.get("path") or "")
    ent = follow_entry(entry_any(path))
    if ent is None:
        raise ApiError("File not found: %s" % path, 404)
    if ent["d"]:
        raise ApiError("%s is a folder" % path)
    size = ent["b"]
    try:
        rng = parse_range(h.headers.get("Range"), size)
    except ApiError as e:
        if e.status == 416:
            return h.send_json({"ok": False, "error": e.msg}, 416, {"Content-Range": "bytes */%d" % size})
        raise
    ctype = guess_type(ent["n"])
    is_pdf = ctype == "application/pdf"
    extra = {
        "Accept-Ranges": "bytes",
        "Content-Security-Policy": CSP_FILE if not is_pdf else "default-src 'self' 'unsafe-inline' blob: data:;",
        "Content-Disposition": content_disposition("inline", ent["n"]),
    }
    start, length, status = 0, size, 200
    if rng:
        start, length, status = rng[0], rng[1] - rng[0] + 1, 206
        extra["Content-Range"] = "bytes %d-%d/%d" % (rng[0], rng[1], size)
    h.stream_begin()
    try:
        h._hdrs(status, ctype, length, extra)
        if length > 0:
            for b in file_chunks(path, start, length):
                h.wfile.write(b)
    finally:
        h.stream_end()


@route("POST", "/api/fs/upload")
def r_fs_upload(h):
    n = h.headers.get("Content-Length")
    length = int(n) if n and n.isdigit() else None
    d = h.q.get("dir") or ""
    name = h.q.get("name") or ""
    overwrite = h.q.get("overwrite") in ("1", "true", "yes")
    if not overwrite:
        out = upload_stream(h.cx(), d, name, h.rfile, length)
        dv_act("upload", "%s -> %s" % (name, d), h.client_address[0], True)
        return out
    cx = h.cx()
    d_clean, name_clean = clean_path(d), valid_name(name)
    if length is None or length < 0:
        raise ApiError("Content-Length required", 411)
    ent = entry_any(d_clean)
    if ent is None or not ent["d"]:
        raise ApiError("Upload folder not found: %s" % d_clean, 404)
    ensure_writable(cx, d_clean)
    final = join_path(d_clean, name_clean)
    arch = arch_of(d_clean)
    direct = (not arch) and pick(d_clean, True) == "direct"
    tmp = join_path(d_clean, ".fv_up_%s.part" % secrets.token_hex(4)) if direct else os.path.join(app_dir("tmp"), "up_" + secrets.token_hex(6))
    got = 0
    try:
        with open(tmp, "wb") as f:
            while got < length:
                b = h.rfile.read(min(UPLOAD_CHUNK, length - got))
                if not b:
                    break
                f.write(b)
                got += len(b)
        if got != length:
            raise ApiError("Upload interrupted (%d of %d bytes received)" % (got, length))
        if direct:
            os.replace(tmp, final)
        else:
            with open(tmp, "rb") as f:
                write_file_from_chunks(cx, final, iter(lambda: f.read(UPLOAD_CHUNK), b""), 0o664)
    finally:
        try:
            os.remove(tmp)
        except OSError:
            pass
    back = entry_any(final)
    dv_act("upload", "Overwrote %s" % final, h.client_address[0], True)
    return {"ok": True, "path": final, "name": name_clean, "size": back["b"] if back else got, "bytes": back["b"] if back else got, "notes": cx.notes}


@route("POST", "/api/fs/zip-extract")
def r_fs_zip_extract(h):
    b = h.body()
    zpath = clean_path(field(b, "path"))
    ent = entry_any(zpath)
    if ent is None or ent["d"]:
        raise ApiError("Archive not found: %s" % zpath, 404)
    dest = parent_of(zpath)
    if not os.path.isfile(zpath):
        raise ApiError("Archive is not directly readable on disk: %s" % zpath, 400)
    dest_real = os.path.realpath(dest)
    count = 0
    with zipfile.ZipFile(zpath, "r") as zf:
        for info in zf.infolist():
            member = info.filename
            if not member or member.startswith("/") or member.startswith("\\"):
                continue
            norm = os.path.normpath(member)
            if norm.startswith("..") or "/../" in ("/" + norm + "/"):
                continue
            target = os.path.realpath(os.path.join(dest_real, norm))
            if target != dest_real and not target.startswith(dest_real + os.sep):
                continue
            if info.is_dir() or member.endswith("/"):
                os.makedirs(target, exist_ok=True)
            else:
                os.makedirs(os.path.dirname(target), exist_ok=True)
                with zf.open(info, "r") as src, open(target, "wb") as dst:
                    shutil.copyfileobj(src, dst)
                count += 1
    dv_act("extract", "%s (%d files)" % (zpath, count), h.client_address[0], True)
    return {"ok": True, "dest": dest, "dir": dest, "extracted": count}


# --- History routes ---

@route("GET", "/api/history")
def r_history_list(h):
    with _HIST_LOCK:
        items = _dv_hist_load()
    return {"ok": True, "items": items}


@route("POST", "/api/history/add")
def r_history_add(h):
    b = h.body()
    path = str(b.get("path") or "").strip()
    if not path:
        raise ApiError("Missing path", 400)
    item = {
        "path": path,
        "name": str(b.get("name") or os.path.basename(path.rstrip("/")) or path),
        "is_dir": bool(b.get("is_dir", False)),
        "action": str(b.get("action") or "opened"),
        "size": _dv_safe_int(b.get("size"), 0),
        "timestamp": float(b.get("timestamp") or time.time()),
    }
    with _HIST_LOCK:
        items = [x for x in _dv_hist_load() if x.get("path") != path]
        items.insert(0, item)
        _dv_hist_save(items[:500])
    return {"ok": True}


@route("POST", "/api/history/remove")
def r_history_remove(h):
    b = h.body()
    paths = set(as_list(b.get("paths") or []))
    with _HIST_LOCK:
        items = [x for x in _dv_hist_load() if x.get("path") not in paths]
        _dv_hist_save(items)
    return {"ok": True}


@route("POST", "/api/history/clear")
def r_history_clear(h):
    with _HIST_LOCK:
        _dv_hist_save([])
    return {"ok": True}


# --- Activity, System, Telemetry, Diagnostics, Logs ---

@route("GET", "/api/activity")
def r_activity(h):
    since = _dv_safe_int(h.q.get("since"), 0)
    with _ACT_LOCK:
        items = [x for x in _ACT_BUF if x["id"] > since]
    return {"ok": True, "items": items}


@route("GET", "/api/system")
def r_system(h):
    is_and = _dv_is_android()
    root_ok = have_root()
    model = _dv_getprop("ro.product.model") if is_and else (platform.node() or "Linux Host")
    if is_and:
        rel = _dv_getprop("ro.build.version.release")
        os_name = "Android %s" % rel if rel else "Android"
    else:
        os_name = "%s %s" % (platform.system(), platform.release())
    return {
        "ok": True,
        "android": is_and,
        "os": os_name,
        "model": model,
        "kernel": platform.release(),
        "arch": platform.machine(),
        "python": platform.python_version(),
        "root": "root" if root_ok else "none",
        "root_label": "Root" if root_ok else "Standard",
        "lan": _dv_lan_ip(),
        "port": PORT,
        "state_dir": app_dir(),
    }


@route("GET", "/api/telemetry")
def r_telemetry(h):
    show_sys = h.q.get("show_system") == "1"
    load = None
    try:
        load = [round(x, 2) for x in os.getloadavg()]
    except Exception:
        pass
    parts = []
    seen_mp = set()
    try:
        rows = read_mountinfo()
        skip_fs = {"proc", "sysfs", "devtmpfs", "devpts", "tmpfs", "cgroup", "cgroup2", "pstore", "debugfs", "tracefs", "securityfs", "selinuxfs", "configfs", "fusectl", "bpf", "mqueue", "hugetlbfs", "overlay"}
        for r in rows:
            mp = r.get("mp") or ""
            fs = r.get("fs") or "?"
            if not mp or mp in seen_mp:
                continue
            if not show_sys and (fs in skip_fs or mp.startswith(("/proc", "/sys", "/dev", "/acct", "/mnt/runtime"))):
                continue
            try:
                du = shutil.disk_usage(mp)
                if du.total <= 0:
                    continue
                seen_mp.add(mp)
                parts.append({"mount": mp, "fs": fs, "used": du.used, "total": du.total})
            except Exception:
                continue
    except Exception:
        pass
    users, _ = _dv_list_users()
    apps_total = 0
    apps_run = 0
    if _dv_is_android():
        rc, out, _ = rsh_text("pm list packages", timeout=10)
        if rc == 0:
            apps_total = sum(1 for l in out.splitlines() if l.startswith("package:"))
        apps_run = len(_dv_running_pkgs())
    return {
        "ok": True,
        "t": time.time(),
        "cpu": _dv_read_cpu(),
        "load": load,
        "cores": os.cpu_count() or 1,
        "mem": _dv_read_mem(),
        "net": _dv_read_net(),
        "battery": _dv_read_battery(),
        "uptime": _dv_read_uptime(),
        "parts": parts[:20],
        "users": {"total": len(users), "active": sum(1 for u in users if u.get("running"))},
        "apps": {"running": apps_run, "total": apps_total},
    }


@route("GET", "/api/diagnostics")
def r_diagnostics(h):
    is_and = _dv_is_android()
    checks = []
    checks.append({"name": "Python", "ok": True, "detail": platform.python_version()})
    checks.append({"name": "Root access", "ok": have_root(), "detail": "Available" if have_root() else "Running without root"})
    sdir = app_dir()
    checks.append({"name": "State directory", "ok": os.path.isdir(sdir) and os.access(sdir, os.W_OK), "detail": sdir})
    sd = "/sdcard" if is_and else os.path.expanduser("~")
    checks.append({"name": "Primary storage", "ok": os.path.isdir(sd) and os.access(sd, os.R_OK), "detail": sd})
    try:
        du = shutil.disk_usage(sd if os.path.isdir(sd) else "/")
        checks.append({"name": "Free space", "ok": du.free > 50 * 1024 * 1024, "detail": "%d MB free" % (du.free // (1024 * 1024))})
    except Exception as e:
        checks.append({"name": "Free space", "ok": False, "detail": str(e)})
    if is_and:
        for tool in ("pm", "am", "dumpsys", "logcat"):
            p = shutil.which(tool) or ("/system/bin/" + tool if os.path.exists("/system/bin/" + tool) else "")
            checks.append({"name": "Tool: " + tool, "ok": bool(p), "detail": p or "not found"})
    return {"ok": True, "checks": checks}


@route("GET", "/api/logs")
def r_logs(h):
    src = (h.q.get("source") or "panel").lower()
    lines = max(20, min(2000, _dv_safe_int(h.q.get("lines"), 400)))
    if src == "panel":
        with _ACT_LOCK:
            buf = list(_ACT_BUF[-lines:])
        text = "\n".join(
            "%s [%s] %s%s" % (
                time.strftime("%H:%M:%S", time.localtime(x["ts"])),
                x["kind"].upper(),
                x["msg"],
                (" (%s)" % x["ip"]) if x.get("ip") else "",
            )
            for x in buf
        )
        return {"ok": True, "text": text or "No panel activity yet."}
    if src == "system":
        if _dv_is_android():
            rc, out, err = rsh_text("logcat -d -t %d" % lines, timeout=15)
            return {"ok": True, "text": (out or err or "No logcat output.").strip()}
        return {"ok": True, "text": "System logcat is available on Android devices."}
    if src == "kernel":
        rc, out, err = rsh_text("dmesg | tail -n %d" % lines, timeout=15)
        return {"ok": True, "text": (out or err or "No kernel messages available.").strip()}
    raise ApiError("Unknown log source: %s" % src, 400)


# --- Users Management routes ---

@route("GET", "/api/users")
def r_users_list(h):
    users, max_u = _dv_list_users()
    return {"ok": True, "users": users, "max_users": max_u}


@route("POST", "/api/users/create")
def r_users_create(h):
    if not _dv_is_android():
        raise ApiError("User creation requires an Android device", 400)
    b = h.body()
    name = str(b.get("name") or "").strip()
    if not name:
        raise ApiError("User name required", 400)
    kind = str(b.get("kind") or "secondary").lower()
    flag = "--guest" if kind == "guest" else ("--profileOf 0 --managed" if kind in ("work", "managed") else "")
    rc, out, err = rsh_text("pm create-user %s %s" % (flag, shlex.quote(name)), timeout=30)
    if rc != 0:
        raise ApiError((err or out or "Failed to create user").strip(), 500)
    m = re.search(r"id\s+(\d+)", out)
    uid = int(m.group(1)) if m else None
    start_err = None
    if uid is not None and b.get("start"):
        rc2, out2, err2 = rsh_text("am start-user %d" % uid, timeout=15)
        if rc2 != 0:
            start_err = (err2 or out2 or "Failed to start user").strip()
    dv_act("users", "Created user %s (id=%s)" % (name, uid), h.client_address[0], True)
    res = {"ok": True, "id": uid, "message": out.strip() or "User created"}
    if start_err:
        res["start_error"] = start_err
    return res


def r_users_dynamic(h, uid_str, op):
    uid = _dv_safe_int(uid_str, -1)
    if uid < 0:
        raise ApiError("Invalid user id", 400)
    if op == "roots":
        return {"ok": True, "roots": _dv_user_roots(uid)}
    if op == "info":
        users, _ = _dv_list_users()
        u = next((x for x in users if x["id"] == uid), None)
        summary = [
            ["ID", str(uid)],
            ["Name", u["name"] if u else ("User %d" % uid)],
            ["Status", "Active" if (u and u.get("running")) else "Inactive"],
            ["Current", "Yes" if (u and u.get("current")) else "No"],
        ]
        details = ""
        if _dv_is_android():
            rc, out, _ = rsh_text("dumpsys user", timeout=10)
            if rc == 0 and out:
                details = out[:8000]
        return {"ok": True, "uid": uid, "summary": summary, "details": details, "roots": _dv_user_roots(uid)}
    if not _dv_is_android():
        raise ApiError("User actions require an Android device", 400)
    if op == "start":
        rc, out, err = rsh_text("am start-user %d" % uid, timeout=20)
    elif op == "stop":
        rc, out, err = rsh_text("am stop-user -f %d" % uid, timeout=20)
    elif op == "switch":
        rc, out, err = rsh_text("am switch-user %d" % uid, timeout=20)
    elif op == "remove":
        if uid == 0:
            raise ApiError("Cannot remove owner user 0", 400)
        rc, out, err = rsh_text("pm remove-user %d" % uid, timeout=30)
    else:
        raise ApiError("Unknown user operation: %s" % op, 404)
    if rc != 0:
        dv_act("users", "%s user %d failed" % (op, uid), h.client_address[0], False)
        raise ApiError((err or out or "Command failed").strip(), 500)
    dv_act("users", "%s user %d" % (op, uid), h.client_address[0], True)
    return {"ok": True, "message": (out or "Done").strip()}


# --- Apps & Services routes ---

@route("GET", "/api/apps")
def r_apps_list(h):
    uid = _dv_safe_int(h.q.get("uid"), 0)
    kind = (h.q.get("kind") or "all").lower()
    inc_all = h.q.get("all", "1") != "0"
    limit = _dv_safe_int(h.q.get("limit"), 0)
    return {"ok": True, "items": _dv_list_apps(uid, kind, inc_all, limit)}


@route("POST", "/api/apps/labels")
def r_apps_labels(h):
    b = h.body()
    ids = as_list(b.get("ids") or [], "ids")
    labels = {}
    pending = 0
    if not _dv_is_android():
        return {"ok": True, "labels": labels, "pending": 0}
    resolved = 0
    for pkg in ids:
        if not _dv_valid_pkg(pkg):
            continue
        if pkg in _DV_LABEL_CACHE:
            labels[pkg] = _DV_LABEL_CACHE[pkg]
            continue
        if resolved >= 25:
            pending += 1
            continue
        apk = ic_installed_apk(pkg)
        if apk:
            try:
                info = apk_info(apk)
                lbl = (info.get("label") or "").strip() if isinstance(info, dict) else ""
                _DV_LABEL_CACHE[pkg] = lbl
                labels[pkg] = lbl
            except Exception:
                _DV_LABEL_CACHE[pkg] = ""
                labels[pkg] = ""
        resolved += 1
    return {"ok": True, "labels": labels, "pending": pending}


@route("GET", "/api/apps/icon")
def r_apps_icon(h):
    pkg = (h.q.get("pkg") or "").strip()
    if not _dv_valid_pkg(pkg):
        return h._hdrs(204, "image/png", 0, cache="private, max-age=120")
    apk = ic_installed_apk(pkg)
    res = ic_icon_of_apk(apk) if apk else None
    if not res:
        return h._hdrs(204, "image/png", 0, cache="private, max-age=300")
    data, mime = res[0], res[1]
    h._hdrs(200, mime, len(data), {"Content-Security-Policy": CSP_FILE}, cache="private, max-age=86400")
    h.wfile.write(data)


@route("GET", "/api/apps/info")
def r_apps_info(h):
    uid = _dv_safe_int(h.q.get("uid"), 0)
    pkg = (h.q.get("id") or "").strip()
    if not _dv_valid_pkg(pkg):
        raise ApiError("Invalid package name", 400)
    apk_paths = _dv_apk_paths(pkg, uid)
    lbl = _DV_LABEL_CACHE.get(pkg, "")
    ver = ""
    if apk_paths and os.path.isfile(apk_paths[0]):
        try:
            ai = apk_info(apk_paths[0])
            if isinstance(ai, dict):
                lbl = lbl or str(ai.get("label") or "")
                ver = str(ai.get("version") or ai.get("versionName") or "")
                _DV_LABEL_CACHE[pkg] = lbl
        except Exception:
            pass
    rows = [["Package", pkg], ["User", str(uid)]]
    if ver:
        rows.append(["Version", ver])
    if apk_paths:
        rows.append(["APK", apk_paths[0]])
        if len(apk_paths) > 1:
            rows.append(["Splits", str(len(apk_paths) - 1)])
    paths = []
    if apk_paths:
        paths.append({"label": "APK folder", "path": os.path.dirname(apk_paths[0])})
    for label, p in [
        ("Internal data", "/storage/emulated/%d/Android/data/%s" % (uid, pkg)),
        ("OBB", "/storage/emulated/%d/Android/obb/%s" % (uid, pkg)),
        ("Private data", "/data/user/%d/%s" % (uid, pkg)),
    ]:
        if os.path.exists(p):
            paths.append({"label": label, "path": p})
    perms = _dv_app_perms(pkg, uid)
    actions = [
        {"key": "open", "label": "Open", "danger": False},
        {"key": "stop", "label": "Force stop", "danger": False},
        {"key": "clearcache", "label": "Clear cache", "danger": False},
        {"key": "clear", "label": "Clear data", "danger": True, "confirm": "Clear all data for %s?" % pkg},
        {"key": "disable", "label": "Disable", "danger": False},
        {"key": "enable", "label": "Enable", "danger": False},
        {"key": "install_other", "label": "Install to users…", "danger": False},
        {"key": "uninstall", "label": "Uninstall", "danger": True, "confirm": "Uninstall %s for user %d?" % (pkg, uid)},
    ]
    return {
        "ok": True,
        "title": pkg,
        "label": lbl,
        "protected": pkg in _DV_CRITICAL_PKGS,
        "rows": rows,
        "paths": paths,
        "perms": perms[:40],
        "actions": actions,
    }


@route("POST", "/api/apps/action")
def r_apps_action(h):
    b = h.body()
    uid = _dv_safe_int(b.get("uid"), 0)
    pkg = str(b.get("id") or "").strip()
    act = str(b.get("action") or "").strip()
    force = bool(b.get("force", False))
    try:
        msg = _dv_app_action(uid, pkg, act, force=force)
        dv_act("apps", "%s %s (u%d)" % (act, pkg, uid), h.client_address[0], True)
        return {"ok": True, "message": msg}
    except ApiError as e:
        if e.status == 409 and pkg in _DV_CRITICAL_PKGS:
            return h.send_json({"ok": False, "error": e.msg, "protected": True}, 409)
        raise


@route("POST", "/api/apps/bulk-action")
def r_apps_bulk_action(h):
    b = h.body()
    ids = as_list(b.get("ids") or [], "ids")
    uid = _dv_safe_int(b.get("uid"), 0)
    act = str(b.get("action") or "").strip()
    results = []
    for pkg in ids:
        try:
            msg = _dv_app_action(uid, pkg, act, force=False)
            results.append({"id": pkg, "ok": True, "msg": msg})
        except ApiError as e:
            results.append({"id": pkg, "ok": False, "msg": e.msg})
    dv_act("apps", "Bulk %s on %d app(s)" % (act, len(ids)), h.client_address[0], True)
    return {"ok": True, "results": results}


@route("GET", "/api/apps/permissions")
def r_apps_permissions(h):
    pkg = (h.q.get("id") or "").strip()
    uid = _dv_safe_int(h.q.get("uid"), 0)
    if not _dv_valid_pkg(pkg):
        raise ApiError("Invalid package name", 400)
    return {"ok": True, "perms": _dv_app_perms(pkg, uid)}


@route("POST", "/api/apps/bulk-permissions")
def r_apps_bulk_permissions(h):
    if not _dv_is_android():
        raise ApiError("Permissions require an Android device", 400)
    b = h.body()
    ids = as_list(b.get("ids") or [], "ids")
    perms = b.get("perms") if isinstance(b.get("perms"), dict) else {}
    uid = _dv_safe_int(b.get("uid"), 0)
    results = []
    for pkg in ids:
        if not _dv_valid_pkg(pkg):
            results.append({"id": pkg, "ok": False, "msg": "Invalid package"})
            continue
        ok_all = True
        msgs = []
        for pm_name, grant in perms.items():
            op = "grant" if grant else "revoke"
            rc, out, err = rsh_text("pm %s --user %d %s %s" % (op, uid, shlex.quote(pkg), shlex.quote(str(pm_name))), timeout=10)
            if rc != 0:
                ok_all = False
                msgs.append((err or out or "failed").strip())
        results.append({"id": pkg, "ok": ok_all, "msg": "; ".join(msgs) or "Done"})
    return {"ok": True, "results": results}


@route("POST", "/api/apps/install-to-users")
def r_apps_install_to_users(h):
    if not _dv_is_android():
        raise ApiError("Requires an Android device", 400)
    b = h.body()
    ids = as_list(b.get("ids") or [], "ids")
    users = b.get("users") if isinstance(b.get("users"), list) else []
    results = []
    for pkg in ids:
        for u in users:
            uid = _dv_safe_int(u, -1)
            if uid < 0 or not _dv_valid_pkg(pkg):
                results.append({"id": pkg, "uid": uid, "ok": False, "msg": "Invalid target"})
                continue
            rc, out, err = rsh_text("pm install-existing --user %d %s" % (uid, shlex.quote(pkg)), timeout=30)
            results.append({"id": pkg, "uid": uid, "ok": rc == 0, "msg": (out or err or "Done").strip()})
    return {"ok": True, "results": results}


@route("POST", "/api/apps/export")
def r_apps_export(h):
    if not _dv_is_android():
        raise ApiError("App export requires an Android device", 400)
    b = h.body()
    pkgs = [p for p in as_list(b.get("pkgs") or [], "pkgs") if _dv_valid_pkg(p)]
    fmts = b.get("formats") if isinstance(b.get("formats"), list) else ["apk"]
    fmt = str(fmts[0] if fmts else "apk").lower()
    dest = str(b.get("dest") or "download").lower()
    if not pkgs:
        raise ApiError("No valid packages selected", 400)
    out_dir = os.path.join("/sdcard/Helm", fmt) if dest == "internal" else os.path.join(app_dir("tmp"), "exp_" + secrets.token_hex(6))
    os.makedirs(out_dir, exist_ok=True)
    saved = 0
    saved_files = []
    for pkg in pkgs:
        apks = _dv_apk_paths(pkg, 0)
        if not apks and fmt != "icons":
            continue
        if fmt == "icons":
            apk = apks[0] if apks else ic_installed_apk(pkg)
            ic = ic_icon_of_apk(apk) if apk else None
            if ic:
                fp = os.path.join(out_dir, pkg + ".png")
                with open(fp, "wb") as f:
                    f.write(ic[0])
                saved_files.append(fp)
                saved += 1
        elif fmt == "apk":
            src = apks[0]
            if os.path.isfile(src):
                fp = os.path.join(out_dir, pkg + ".apk")
                shutil.copy2(src, fp)
                saved_files.append(fp)
                saved += 1
        elif fmt in ("apks", "xpk"):
            ext = "xapk" if fmt == "xpk" else "apks"
            fp = os.path.join(out_dir, "%s.%s" % (pkg, ext))
            with zipfile.ZipFile(fp, "w", zipfile.ZIP_DEFLATED) as zf:
                for p in apks:
                    if os.path.isfile(p):
                        zf.write(p, os.path.basename(p))
                if fmt == "xpk":
                    ic = ic_icon_of_apk(apks[0])
                    if ic:
                        zf.writestr("icon.png", ic[0])
                    manifest = {"package_name": pkg, "xapk_version": 2, "split_apks": [{"id": os.path.splitext(os.path.basename(p))[0], "file": os.path.basename(p)} for p in apks]}
                    zf.writestr("manifest.json", json.dumps(manifest))
            saved_files.append(fp)
            saved += 1
    if dest == "internal":
        dv_act("apps", "Exported %d %s file(s) to %s" % (saved, fmt, out_dir), h.client_address[0], True)
        return {"ok": True, "saved": saved, "folder": out_dir}
    if not saved_files:
        raise ApiError("Nothing could be exported", 404)
    if len(saved_files) == 1:
        send_path = saved_files[0]
        dl_name = os.path.basename(send_path)
    else:
        dl_name = "apps_%s.zip" % fmt
        send_path = os.path.join(out_dir, dl_name)
        with zipfile.ZipFile(send_path, "w", zipfile.ZIP_DEFLATED) as zf:
            for fp in saved_files:
                zf.write(fp, os.path.basename(fp))
    tok = secrets.token_urlsafe(16)
    sz = os.path.getsize(send_path)
    with _DV_EXPORT_LOCK:
        _DV_EXPORTS[tok] = {"path": send_path, "dir": out_dir, "name": dl_name, "ts": time.time()}
    return {"ok": True, "token": tok, "name": dl_name, "size": sz}


@route("GET", "/api/apps/export-get")
def r_apps_export_get(h):
    tok = h.q.get("token") or ""
    with _DV_EXPORT_LOCK:
        v = _DV_EXPORTS.pop(tok, None)
    if not v or not os.path.isfile(v["path"]):
        raise ApiError("Export expired or not found", 404)
    sz = os.path.getsize(v["path"])
    ctype = guess_type(v["name"])
    h.stream_begin()
    try:
        h._hdrs(200, ctype, sz, {"Content-Disposition": content_disposition("attachment", v["name"]),
                                  "Content-Security-Policy": CSP_FILE})
        with open(v["path"], "rb") as f:
            while True:
                buf = f.read(CHUNK)
                if not buf:
                    break
                h.wfile.write(buf)
    finally:
        h.stream_end()
        try:
            shutil.rmtree(v["dir"], ignore_errors=True)
        except Exception:
            pass


@route("POST", "/api/apps/check")
def r_apps_check(h):
    b = h.body()
    pkgs = [p for p in as_list(b.get("pkgs") or [], "pkgs") if _dv_valid_pkg(p)]
    items = []
    for pkg in pkgs:
        found = bool(_dv_apk_paths(pkg, 0)) if _dv_is_android() else False
        items.append({"pkg": pkg, "found": found})
    users, _ = _dv_list_users()
    return {"ok": True, "items": items, "users": [{"id": u["id"], "name": u["name"]} for u in users]}


@route("POST", "/api/apps/tool")
def r_apps_tool(h):
    if not _dv_is_android():
        raise ApiError("Package tool requires an Android device", 400)
    b = h.body()
    pkg = str(b.get("pkg") or "").strip()
    steps = b.get("steps") if isinstance(b.get("steps"), list) else []
    force = bool(b.get("force", False))
    results = []
    for st in steps:
        if not isinstance(st, dict):
            continue
        act = str(st.get("action") or "").strip()
        uids = st.get("users") if isinstance(st.get("users"), list) else [0]
        for u in uids:
            uid = _dv_safe_int(u, 0)
            try:
                if act == "install":
                    rc, out, err = rsh_text("pm install-existing --user %d %s" % (uid, shlex.quote(pkg)), timeout=30)
                    results.append({"action": act, "uid": uid, "ok": rc == 0, "skip": False, "msg": (out or err or "Done").strip()})
                else:
                    msg = _dv_app_action(uid, pkg, act, force=force)
                    results.append({"action": act, "uid": uid, "ok": True, "skip": False, "msg": msg})
            except ApiError as e:
                results.append({"action": act, "uid": uid, "ok": False, "skip": e.status == 409, "msg": e.msg})
    return {"ok": True, "results": results}


@route("POST", "/api/logout")
def r_logout(h):
    Sessions.drop(h.sid)
    h.send_json({"ok": True}, 200, {"Set-Cookie": "%s=; Path=/; Max-Age=0; HttpOnly; SameSite=Strict" % SESSION_COOKIE})


# ===== 13. HTML EMBEDDING AND PATCHING, CLI, main() AND SELF-TEST =====

# --- front-end surgery: the new JavaScript blocks ---
# Each block replaces a fake-data region of the original HTML (see PATCHES below).

JS_API = r"""/* ---------- AnTool API client ---------- */
const api=(()=>{
  const hdrs=()=>({'Content-Type':'application/json','X-FV':'1','X-FV-Auto':S.pf.automount?'1':'0','X-FV-Ovl':S.pf.ovl?'1':'0'});
  const JOB={id:null};
  async function call(method,path,body,sig){
    let r;
    try{r=await fetch(path,{method,credentials:'same-origin',headers:hdrs(),body:body==null?undefined:JSON.stringify(body),signal:sig})}
    catch(e){if(e&&e.name=='AbortError')throw e;throw new Error('Lost connection to AnTool')}
    if(r.status==401){location.replace('/');throw new Error('Session expired. Enter the PIN again.')}
    let j;try{j=await r.json()}catch(e){throw new Error('Unexpected reply from AnTool (HTTP '+r.status+')')}
    if(j&&j.notes&&j.notes.length)RMN=j.notes.join(' · ');
    if(!j||!j.ok){const e=new Error((j&&j.error)||'Request failed (HTTP '+r.status+')');e.status=r.status;throw e}
    return j;
  }
  /* Long work runs as a server job: poll every 400 ms, show the real message and percent, allow cancel.
     `start` is a job id or a function that starts the job and resolves to {job}; onProgress gets every poll. */
  async function job(start,onProgress){
    const id=typeof start=='function'?(await start()).job:start;
    JOB.id=id;const card=$('#upc'),x=$('#upx');let lastMsg='';
    card.classList.add('on');if(x)x.style.display='';bar(1);
    try{
      for(;;){
        const j=await call('GET','/api/job?id='+enc(id));
        $('#upn').textContent=j.msg||'Working';$('#upp').textContent=Math.round(j.pct)+'%';$('#upb').style.width=j.pct+'%';
        $('#bar').style.width=Math.max(8,Math.min(95,j.pct))+'%';
        if(j.msg&&j.msg!=lastMsg&&j.state=='running'){lastMsg=j.msg;toast(j.msg,1500)}
        if(onProgress)onProgress(j);
        if(j.state=='done'){if(j.result&&j.result.notes&&j.result.notes.length)RMN=j.result.notes.join(' · ');return j.result||{ok:true}}
        if(j.state=='error')throw new Error(j.msg||'Failed');
        if(j.state=='cancelled')throw new Error('Cancelled');
        await new Promise(r=>setTimeout(r,400));
      }
    }finally{card.classList.remove('on');$('#upb').style.width='0';if(x)x.style.display='none';JOB.id=null;bar(0)}
  }
  (()=>{const c=$('#upc');if(!c||$('#upx'))return;const b=document.createElement('button');b.id='upx';b.className='btn btn-g';b.textContent='Cancel';
    b.style.cssText='display:none;margin-top:8px;width:100%';b.addEventListener('click',()=>{if(JOB.id)call('POST','/api/job_cancel',{id:JOB.id}).catch(()=>{})});c.appendChild(b)})();
  const start=async(path,body)=>{const j=await call('POST',path,body);return j.job?job(j.job):j};
  return {
    call,job,start,
    info:()=>call('GET','/api/info'),
    list:async p=>{const j=await call('GET','/api/list?path='+enc(p||'/sdcard'));j.items=j.items.map(prep);return j},
    search:async(base,q,sig)=>{const j=await call('GET','/api/search?base='+enc(base)+'&q='+enc(q),null,sig);j.items=j.items.map(prep);return j},
    mkdir:a=>call('POST','/api/mkdir',a),
    touch:a=>call('POST','/api/touch',a),
    rename:a=>call('POST','/api/rename',a),
    duplicate:a=>call('POST','/api/duplicate',a),
    transfer:(a,move)=>start(move?'/api/move':'/api/copy',{paths:a.paths,dest:a.dest,keep:!!S.pf.keepperm}),
    delete:a=>call('POST','/api/delete',{paths:a.paths,secure:!!S.pf.securedel}),
    chmod:async a=>{const j=await call('POST','/api/chmod',a);if(j.item)prep(j.item);return j},
    chmod_batch:a=>call('POST','/api/chmod_batch',a),
    mounts:()=>call('GET','/api/mounts'),
    remount:a=>call('POST','/api/remount',a),
    read:p=>call('GET','/api/read?path='+enc(p)),
    save:a=>call('POST','/api/save',a),
    zip:a=>start('/api/zip',a),
    batchTargets:a=>call('POST','/api/batch_targets',a),
    batchContent:a=>call('POST','/api/batch_content',a),
    apkInfo:paths=>call('POST','/api/apkinfo',{paths}),
    scan:(root,kind,scope)=>call('GET','/api/scan?root='+enc(root)+'&kind='+kind+'&scope='+scope),
    verify:p=>call('GET','/api/afs/verify?path='+enc(p))
  };
})();

"""

JS_LOADINFO = r"""async function loadInfo(){
  try{
    const j=await api.info();S.info=j;const s=j.storage;
    if(s){$('#vt').textContent=s.used_gb+' GB of '+s.total_gb+' GB';$('#vm').style.width=s.percent+'%'}
    $('#sbs').textContent=((j.device.manufacturer||'')+' '+(j.device.model||'')).trim()+' · Android '+j.device.android;
    const d=$('#rdot');d.style.background=j.root?'var(--accent)':'var(--text2)';d.title=j.root_text||'';
  }catch(e){}
}

"""

JS_THUMB = r"""const th=(S.pf.thumbs&&it.t=='image'&&!it.d)?`<span class="thw"><img loading="lazy" decoding="async" alt="" src="/api/thumb?path=${enc(it.path)}&w=${S.pf.perf=='high'?256:160}&v=${S.tv}" onerror="this.parentNode.remove()"></span>`:(S.pf.appic&&it.ai)?`<span class="thw ap"><img loading="lazy" decoding="async" fetchpriority="low" alt="" src="/api/appicon?path=${enc(it.path)}${it.d?'&k=d':'&m='+it.m+'&b='+it.b}&v=${S.tv}" onload="this.parentNode.classList.add('ok')" onerror="this.parentNode.remove()"></span>`:'';
    """

# it.ai: 1 = app file, 2 = folder that stands for an app (package data folder, /data/app/..., /system/app/...)
JS_APPKIND = r"""const PKGN=/^[A-Za-z]\w*(?:\.\w+)+$/;
const appKind=it=>{
  if(it.afs)return 0;
  if(!it.d)return it.t=='apk'?1:0;
  const p=dn(it.path),n=it.n;
  if(/^\/(?:data\/(?:data|user\/\d+|user_de\/\d+)|(?:sdcard|storage\/emulated\/\d+|data\/media\/\d+)\/Android\/(?:data|obb|media))$/.test(p))return PKGN.test(n)?2:0;
  if(/^\/data\/app(?:\/~~[^\/]+)?$/.test(p))return n.includes('-')&&PKGN.test(n.split('-')[0])?2:0;
  return /^(?:\/system)?(?:\/(?:system_ext|product|vendor|odm|oem|my_\w+))?\/(?:priv-)?app$/.test(p)?2:0;
};
const apIc=e=>`<span class="apic"><i class="fa-brands fa-android"></i>${S.pf.appic?`<img alt="" loading="lazy" decoding="async" fetchpriority="low" src="/api/appicon?path=${enc(e.path)}&m=${e.m}&b=${e.b}&v=${S.tv}" onload="this.classList.add('ok')" onerror="this.remove()">`:''}</span>`;
const prep=it=>{it.t=it.afs?'afs':it.d?'folder':typeOf(it.n);it.s=it.d?'Folder':hs(it.b);it.ai=appKind(it);return it};"""

JS_SEARCH = r"""async function doSearch(q){
  q=q.trim();if(!q)return;const n=++S.sn;
  if(S.sa)S.sa.abort();const ac=S.sa=new AbortController();bar(1);
  try{const j=await api.search(S.p,q,ac.signal);if(n!=S.sn||q!=S.q.trim())return;S.sres=j.items;render();if(j.truncated)toast('Showing the first '+j.items.length+' matches',2600)}
  catch(e){if(e&&e.name=='AbortError')return;if(n==S.sn)toast(e.message,3500)}
  finally{if(S.sa===ac)S.sa=null;bar(0)}
}
"""

JS_DEL = r"""function del(a){
  if(!a.length)return;
  dlg('Delete',`Permanently delete ${a.length>1?a.length+' items':esc(a[0].n)}? This cannot be undone.`,'Delete',()=>{
    const ps=a.map(x=>x.path);
    mut(async()=>{const j=await api.delete({paths:ps});const bad=new Set((j.failed||[]).map(f=>f.path));ps.forEach(p=>{if(!bad.has(p)){S.sel.delete(p);S.fav.delete(p)}});ff();return j},j=>'Deleted '+j.done+(j.done==1?' item':' items'))},1);
}
"""

JS_APKNAME = r"""function apkName(info,p,ext){
  const sp=p.style=='spaces',sep=sp?' ':'_';
  const app=sanitizeName(info.app_name,sp);
  const ver=info.version_name?sanitizeName(info.version_name,sp):'';
  const pkg=sanitizeName(info.package,false);
  let stem=app;
  if(p.format=='2')stem=ver?`${app}${sep}v${ver}`:app;
  else if(p.format=='3')stem=`${app}${sep}(${pkg})`;
  else if(p.format=='4')stem=ver?`${app}${sep}v${ver}${sep}(${pkg})`:`${app}${sep}(${pkg})`;
  return stem+'.'+(ext||'apk');
}

"""

JS_BATCH = r"""async function bPreview(){
  clearTimeout(B.tmr);
  if(!B.items.length){$('#bpv').innerHTML='<div class="bnote">No targets in current scope.</div>';$('#bapply').disabled=true;$('#bsum').textContent='';return}
  const p=bParams(),op=B.op,seq=++B.seq;
  const sorted=[...B.items].sort((a,b)=>dn(a.path).localeCompare(dn(b.path))||naturalKey(bn(a.path)).join('/').localeCompare(naturalKey(bn(b.path)).join('/')));
  try{
    if(op.id=='sort_ext'){
      const rows=sorted.filter(it=>!it.d).map(it=>{
        const name=bn(it.path),ext=(name.includes('.')?name.split('.').pop():'').toLowerCase()||'no_extension';
        return {path:it.path,old:name,new:ext+'/'+name,dest:jp(bBase(),ext),dir:dn(it.path),d:false,same:dn(it.path)==jp(bBase(),ext)};
      });
      return bShow({kind:'sort',rows,total:rows.length,changed:rows.filter(r=>!r.same).length,unchanged:rows.filter(r=>r.same).length,errors:0});
    }
    if(op.id=='content'){
      if(!p.text)throw new Error('Enter the target string');
      const files=sorted.filter(it=>!it.d);
      const j=await api.batchContent({paths:files.map(f=>f.path),mode:p.mode,text:p.text,replace:p.replace||'',pos:p.pos||'append',dry:true});
      if(seq!=B.seq)return;
      const by=new Map(j.files.map(f=>[f.path,f]));let matches=0,changed=0;
      const rows=files.map(it=>{
        const f=by.get(it.path)||{count:0},base={old:bn(it.path),dir:dn(it.path)};
        if(f.skipped)return {...base,status:'none',note:'skipped: '+f.skipped};
        matches+=f.count;if(f.changed)changed++;
        return p.mode=='search'?{...base,status:f.count?'match':'none',note:f.count?f.count+' match(es)':'no matches'}
          :{...base,status:f.changed?'modify':'none',note:f.changed?'will '+p.mode+(f.count>1?' ('+f.count+')':''):'no change'};
      });
      return bShow({kind:'content',mode:p.mode,rows,total:rows.length,changed,matches,skipped:0});
    }
    if(op.id=='apk'){
      const files=sorted.filter(it=>!it.d&&/\.(apk|apks|apkm|xapk|xpk)$/i.test(it.path));
      const j=files.length?await api.apkInfo(files.map(f=>f.path)):{info:{}};
      if(seq!=B.seq)return;
      const rows=files.map(it=>{
        const info=j.info[it.path],old=bn(it.path),dir=dn(it.path);
        if(!info||!info.package)return {path:it.path,dir,old,new:old,err:'No APK metadata'};
        return {path:it.path,dir,old,new:apkName(info,p,old.split('.').pop().toLowerCase()),info:`${info.package} v${info.version_name}`};
      });
      rows.forEach(r=>r.same=r.new==r.old);
      return bShow({kind:'apk',rows,total:rows.length,changed:rows.filter(r=>!r.err&&!r.same).length,unchanged:rows.filter(r=>!r.err&&r.same).length,errors:rows.filter(r=>r.err).length});
    }
    const rows=sorted.map((it,i)=>{
      const old=bn(it.path);
      try{
        const nw=calcNewName(old,it.d,it.b,it.m,op,p,i);
        return {path:it.path,dir:dn(it.path),d:it.d,old,new:nw,same:nw==old};
      }catch(e){
        return {path:it.path,dir:dn(it.path),d:it.d,old,new:old,same:true,err:e.message};
      }
    });
    return bShow({kind:'rename',rows,total:rows.length,changed:rows.filter(r=>!r.err&&!r.same).length,unchanged:rows.filter(r=>!r.err&&r.same).length,errors:rows.filter(r=>r.err).length});
  }catch(e){
    if(seq!=B.seq)return;
    B.res=null;$('#bpv').innerHTML=`<div class="bnote">${esc(e.message)}</div>`;$('#bapply').disabled=true;$('#bsum').textContent='';
  }
}
function bApply(){
  if(B.busy||!B.res)return;
  const op=B.op,r=B.res,p=bParams();
  const go=async()=>{
    B.busy=1;$('#bapply').disabled=true;bar(1);
    const errs=[];let done=0;const renames=[];
    try{
      if(op.id=='sort_ext'){
        const by={};r.rows.filter(x=>!x.same).forEach(x=>(by[x.dest]=by[x.dest]||[]).push(x));
        for(const dest of Object.keys(by)){
          try{await api.mkdir({dir:dn(dest),name:bn(dest)})}catch(e){if(!/already exists/i.test(e.message))throw e}
          const j=await api.transfer({paths:by[dest].map(x=>x.path),dest},true);
          done+=j.done||0;(j.failed||[]).forEach(f=>errs.push(f.error));
          const bad=new Set((j.failed||[]).map(f=>f.path));
          by[dest].forEach(x=>{if(!bad.has(x.path))renames.push({old:x.path,new:jp(dest,bn(x.path))})});
        }
      }else if(op.id=='content'){
        const j=await api.batchContent({paths:B.items.filter(it=>!it.d).map(it=>it.path),mode:p.mode,text:p.text,replace:p.replace||'',pos:p.pos||'append',dry:false});
        done=j.changed;j.files.forEach(f=>{if(f.skipped)errs.push(bn(f.path)+': '+f.skipped)});
      }else{
        /* Collision safe: names that other items in this batch are about to take are freed first through temporary names. */
        const rows=r.rows.filter(x=>!x.err&&!x.same);
        const moving=new Set(rows.map(x=>x.dir+'/'+x.old)),staged=[],direct=[];
        rows.forEach((x,i)=>(moving.has(x.dir+'/'+x.new)?staged:direct).push([x,i]));
        for(const [x,i] of staged){
          try{const t='.fvtmp_'+Math.random().toString(36).slice(2,8)+'_'+i;const mv=await api.rename({path:x.path,new_name:t});x.tmp=mv.path}
          catch(e){errs.push(x.old+': '+e.message)}
        }
        for(const [x] of direct){
          try{const mv=await api.rename({path:x.path,new_name:x.new});renames.push({old:x.path,new:mv.path});done++}
          catch(e){errs.push(x.old+': '+e.message)}
        }
        for(const [x] of staged){
          if(!x.tmp)continue;
          try{const mv=await api.rename({path:x.tmp,new_name:x.new});renames.push({old:x.path,new:mv.path});done++}
          catch(e){errs.push(x.old+': '+e.message);try{await api.rename({path:x.tmp,new_name:x.old})}catch(_){}}
        }
      }
      const map=new Map(renames.map(x=>[x.old,x.new]));
      B.items=B.items.map(it=>map.has(it.path)?{...it,path:map.get(it.path),n:bn(map.get(it.path))}:it);
      B.carried=1;bCount();
      const msg=`✅ ${done} done`+(errs.length?` · ${errs.length} failed: ${errs[0]}`:'');
      $('#bpv').innerHTML=`<div class="bnote${errs.length?'':' good'}">${esc(msg)}</div>`;
      $('#bsum').textContent='';B.res={done};toast(msg,errs.length?6000:3200);
    }catch(e){toast(e.message,5200);$('#bapply').disabled=false}
    finally{B.busy=0;bar(0)}
    reload();loadInfo();
  };
  const ask=op.id=='content'?`Modify text in ${r.changed} file(s)? The originals are backed up first.`:op.danger;
  ask?dlg('Confirm',esc(ask),'Apply',go,1):go();
}
"""

JS_DL = r"""function dl(a){
  if(!a||!a.length)return;
  const go=(u,n)=>{const l=document.createElement('a');l.href=u;if(n)l.download=n;l.rel='noopener';l.style.display='none';document.body.appendChild(l);l.click();l.remove()};
  const files=a.filter(x=>!x.d),dirs=a.filter(x=>!!x.d);
  if(!dirs.length){
    if(files.length===1){go('/api/dl?path='+enc(files[0].path),files[0].n);toast('Downloading '+files[0].n,1600);return}
    toast('Downloading '+files.length+' files...',2200);
    files.forEach((it,i)=>setTimeout(()=>go('/api/dl?path='+enc(it.path),it.n),i*350));
    return;
  }
  files.forEach((it,i)=>setTimeout(()=>go('/api/dl?path='+enc(it.path),it.n),i*350));
  dirs.forEach((dir,idx)=>{
    const delay=(files.length*350)+(idx*400);
    setTimeout(()=>{
      api.call('POST','/api/dlprep',{paths:[dir.path]}).then(j=>{
        const name=j.name||(dir.n+'.tar');
        toast('Downloading '+name,2200);
        go('/api/dltar?t='+enc(j.t),name);
      }).catch(e=>toast('Download failed: '+(e&&e.message||e),4200));
    },delay);
  });
}
"""

JS_VIEWER = r"""/* ---------- Viewer & Editor ---------- */
const V={it:null,list:[],i:0,dirty:0,orig:'',crlf:0,enc:'utf-8',ta:null,prev:0,url:''};
const isHtml=it=>/\.html?$/i.test(it.n);
const fmtDur=s=>{s=Math.round(s);const h=Math.floor(s/3600),m=Math.floor(s%3600/60),x=s%60;return(h?h+':'+String(m).padStart(2,'0'):m)+':'+String(x).padStart(2,'0')};
function openItem(it){
  if(it.afs){toast('Opening '+it.n+' · reading partition tables…',1100);return nav(it.path)}
  if(it.d)return nav(it.path);
  const t=it.t;
  if(t=='image'||t=='video'||t=='audio')return viewMedia(it);
  if(t=='doc'||t=='code'||t=='file')return viewText(it);
  dl([it]);
}
function showVW(it){V.it=it;V.prev=0;V.url='';$('#vwt').textContent=it.n;$('#vw').classList.add('on');$('#vsave').style.display='none';['#vweb','#vrel','#vopen'].forEach(i=>$(i).style.display='none');$('#vdirty').textContent='';$('#vprev').style.display=$('#vnext').style.display='none'}
function closeVW(force){
  if(V.dirty&&!force){dlg('Unsaved changes','Discard edits to '+esc(V.it.n)+'?','Discard',()=>closeVW(1),1);return}
  $('#vw').classList.remove('on');$('#vwb').innerHTML='';V.it=null;V.dirty=0;V.ta=null;
}
function viewMedia(it){V.list=S.v.filter(x=>!x.d&&x.t==it.t);V.i=Math.max(0,V.list.findIndex(x=>x.path==it.path));showMedia(it)}
function showMedia(it){
  showVW(it);V.ta=null;
  const u='/api/dl?inline=1&path='+enc(it.path),b=$('#vwb');
  const fail=()=>{if(V.it&&V.it.path==it.path)b.innerHTML=`<div class="errbox"><i class="fa-solid fa-triangle-exclamation fa-3x"></i><p>This browser cannot display ${esc(it.n)}</p><div class="m-acts" style="justify-content:center"><button class="btn btn-a" data-a="vdl">Download</button></div></div>`};
  if(it.t=='image'){
    b.innerHTML=`<img class="vimg" alt="${esc(it.n)}" src="${u}">`;
    const im=b.querySelector('img');im.onerror=fail;
    im.onload=()=>{if(V.it&&V.it.path==it.path)$('#vwt').textContent=it.n+' · '+im.naturalWidth+'×'+im.naturalHeight+' · '+it.s};
  }else{
    const el=document.createElement(it.t=='video'?'video':'audio');el.controls=true;el.preload='metadata';el.src=u;if(S.pf.auto)el.autoplay=true;
    if(it.t=='audio')el.style.width='min(92vw,540px)';
    el.addEventListener('loadedmetadata',()=>{const d=el.duration;if(V.it&&V.it.path==it.path&&isFinite(d))$('#vwt').textContent=it.n+' · '+fmtDur(d)+(it.t=='video'&&el.videoWidth?' · '+el.videoWidth+'×'+el.videoHeight:'')});
    el.addEventListener('error',fail);
    b.innerHTML='';b.appendChild(el);
  }
  $('#vprev').style.display=$('#vnext').style.display=V.list.length>1?'':'none';
}
function vnav(d){if(V.list.length<2||V.ta)return;V.i=(V.i+d+V.list.length)%V.list.length;showMedia(V.list[V.i])}
async function viewText(it){
  showVW(it);V.ta=null;V.dirty=0;
  $('#vwb').innerHTML='<div class="s-isub" style="padding:24px">Loading…</div>';
  let j;
  try{j=await api.read(it.path)}
  catch(e){if(!V.it||V.it.path!=it.path)return;$('#vw').classList.remove('on');$('#vwb').innerHTML='';V.it=null;toast(e.message=='Binary file'?'Binary file. Use Download to save it.':e.message,4200);return}
  if(!V.it||V.it.path!=it.path)return;
  const txt=j.content;V.enc=j.enc||'utf-8';
  V.crlf=!!j.crlf;V.orig=txt.replace(/\r\n/g,'\n');
  const ta=document.createElement('textarea');ta.className='ed'+(S.pf.wrap?'':' nw');ta.spellcheck=false;ta.setAttribute('autocapitalize','off');ta.setAttribute('autocorrect','off');ta.setAttribute('wrap',S.pf.wrap?'soft':'off');ta.value=V.orig;
  ta.addEventListener('input',()=>{V.dirty=ta.value!==V.orig;$('#vdirty').textContent=V.dirty?'● unsaved':'';$('#vsave').disabled=!V.dirty});
  ta.addEventListener('keydown',e=>{if(e.key=='Tab'){e.preventDefault();ta.setRangeText('\t',ta.selectionStart,ta.selectionEnd,'end');ta.dispatchEvent(new Event('input'))}});
  $('#vwb').innerHTML='';$('#vwb').appendChild(ta);V.ta=ta;
  $('#vsave').style.display='';$('#vsave').disabled=true;
  $('#vrel').style.display='';if(isHtml(it)){$('#vweb').style.display='';$('#vweb').title='View as web page';$('#vweb').innerHTML='<i class="fa-solid fa-globe"></i>'}
}
async function vReload(){
  const it=V.it;if(!it)return;
  if(V.prev){vWeb();return}
  if(V.dirty){dlg('Unsaved changes','Reload '+esc(it.n)+' from disk and discard edits?','Reload',()=>viewText(it),1);return}
  await viewText(it);toast('Reloaded '+it.n,1400);
}
async function vWeb(){
  const it=V.it;if(!it)return;
  if(V.prev){await viewText(it);return}
  if(V.dirty){await saveText();if(V.dirty)return}
  const html=V.ta?V.ta.value:V.orig;
  V.prev=1;
  const iframe=document.createElement('iframe');
  iframe.className='wv';
  iframe.setAttribute('sandbox','allow-scripts allow-modals');
  iframe.srcdoc=html;
  $('#vwb').innerHTML='';$('#vwb').appendChild(iframe);V.ta=null;
  $('#vsave').style.display='none';$('#vdirty').textContent='';
  $('#vweb').title='Back to code';$('#vweb').innerHTML='<i class="fa-solid fa-code"></i>';
}
async function saveText(){
  if(!V.ta||!V.dirty)return;const it=V.it,btn=$('#vsave');btn.disabled=true;btn.textContent='Saving…';
  try{
    let c=V.ta.value;if(V.crlf)c=c.replace(/\n/g,'\r\n');
    const j=await api.save({path:it.path,content:c,enc:V.enc});
    V.orig=V.ta.value;V.dirty=0;$('#vdirty').textContent='';
    toast('Saved '+it.n+' ('+j.how+')');reload();loadInfo();
  }catch(e){btn.disabled=false;toast(e.message,5200)}
  finally{btn.textContent='Save'}
}

function uploadFiles(files){
  files=[...files];if(!files.length)return;
  const dir=S.p,card=$('#upc');let i=0,ok=0;const fail=[];
  card.classList.add('on');if($('#upx'))$('#upx').style.display='none';
  const next=()=>{
    if(i>=files.length){
      card.classList.remove('on');$('#upb').style.width='0';
      toast(fail.length?`Uploaded ${ok}, failed ${fail.length}: ${fail[0]}`:`Uploaded ${ok} file${ok==1?'':'s'} to ${dir}`,fail.length?6000:2800);
      if(S.p==dir)reload();loadInfo();return;
    }
    const f=files[i++],x=new XMLHttpRequest();
    $('#upn').textContent=`Uploading ${i}/${files.length} · ${f.name}`;$('#upp').textContent='0%';$('#upb').style.width='0';
    x.open('POST','/api/upload?dir='+enc(dir)+'&name='+enc(f.name));
    x.setRequestHeader('X-FV','1');x.setRequestHeader('X-FV-Auto',S.pf.automount?'1':'0');x.setRequestHeader('X-FV-Ovl',S.pf.ovl?'1':'0');
    x.upload.onprogress=e=>{if(e.lengthComputable){const p=Math.round(e.loaded*100/e.total);$('#upp').textContent=p+'%';$('#upb').style.width=p+'%'}};
    x.onload=()=>{
      let j={};try{j=JSON.parse(x.responseText)}catch(e){}
      if(x.status==401){location.replace('/');return}
      if(j.ok){ok++;if(j.notes&&j.notes.length)RMN=j.notes.join(' · ')}else fail.push(f.name+': '+(j.error||'HTTP '+x.status));
      next();
    };
    x.onerror=()=>{fail.push(f.name+': Lost connection to AnTool');next()};
    x.send(f);
  };
  next();
}

"""

JS_ACT = r"""act:el=>el.dataset.k=='mounts'?openMounts():el.dataset.k=='cache'?api.call('POST','/api/thumbs/clear',{}).then(j=>{S.tv=Date.now();render();toast('Thumbnail cache cleared ('+j.removed+' files)')}).catch(e=>toast(e.message,3500)):dlg('Reset all settings','Restore the default preferences? Your files are not touched.','Reset',()=>{
    S.pf={...PF0};S.view='grid';S.sort='name';save();ap();rs();reload();toast('Settings reset')
  },1),
  """

JS_SCAN = r"""/* ---------- tool file lists: real scans from the server ---------- */
const TSC={photos:{key:'',items:[]},audio:{key:'',items:[]},apk:{key:'',items:[]}};
const phImgs=()=>TSC.photos.items,auFiles=()=>TSC.audio.items,apkList=()=>TSC.apk.items;
const apkAct=a=>{const s=a&&a.package&&S.apkSt?S.apkSt[a.package]:null;if(!s)return 'Install';const iv=+s.version_code||0,fv=+a.version_code||0;return fv>iv?'Update':fv==iv?'Reinstall':'Downgrade'};
let _scanSeq=0;
async function apkMeta(){
  const items=TSC.apk.items,info={};
  for(let i=0;i<items.length;i+=50){const j=await api.apkInfo(items.slice(i,i+50).map(e=>e.path));Object.assign(info,j.info)}
  items.forEach(e=>{e.apk=info[e.path]||null});
  try{const s=await api.call('GET','/api/apk/state');S.apkSt=s.installed;S.inst={};Object.keys(s.installed).forEach(k=>S.inst[k]=s.installed[k].installer||'unknown')}
  catch(e){S.apkSt=null;S.inst={}}
}
async function tpScan(t,force){
  const kind=t=='photos'?'image':t=='audio'?'audio':'apk',scope=t=='photos'?TPS.photos.sc:t=='audio'?0:2;
  const key=S.p+'|'+scope;if(!force&&TSC[t].key==key)return;
  const seq=++_scanSeq;TSC[t].key=key;
  try{
    const j=await api.scan(S.p,kind,scope);if(seq!=_scanSeq)return;
    TSC[t].items=j.items.map(e=>prep({...e,dir:dn(e.path)}));
    if(t=='apk')await apkMeta();
    if(S.cur==t)tpr();
    if(j.truncated)toast('Showing the first '+j.items.length+' files',2400);
  }catch(e){if(seq==_scanSeq){TSC[t].items=[];TSC[t].key='';if(S.cur==t)tpr();toast(e.message,3500)}}
}
"""

JS_RUNNERS = r"""async function phRun(){
  const c=TPS.photos,a=c.act,im=phImgs();
  if(!im.length)return toast('No images found in this scope',2600);
  if(a==0&&!(+c.w>0&&+c.h>0))return toast('Enter a width and height in pixels',2600);
  try{
    const j=await api.start('/api/photos',{paths:im.map(e=>e.path),dir:S.p,act:a,w:c.w,h:c.h,rm:c.rm,pc:c.pc,hex:c.hex,ord:c.ord,lay:c.lay,per:c.per,fmt:c.fmt,spd:c.spd,ocr:c.ocr,spl:c.spl});
    await reload();loadInfo();tpr();
    toast(`${PH_A[a]} done · ${j.done} output${j.done==1?'':'s'} in ${j.name}`,3200);
  }catch(e){toast(e.message,5200)}
}

function auRun(){const c=TPS.audio,l=auFiles();if(!l.length)return toast('No audio files here',2400);
  const ml=AM[c.fmt],vb=ml&&ml[c.mode]=='VBR',q=ml?(vb?['Low','Mid','High'][c.br]:BRS[c.br]+'k'):['Auto','16-bit','24-bit','32-bit'][c.dep];
  const sm=`${AF[c.fmt]} · ${ml?ml[c.mode]+' ':''}${q} · ${['Auto','22050','44100','48000'][c.sr]} Hz · ${['Auto','Mono','Stereo'][c.ch]}${c.ts||c.te?' · trim '+(c.ts||'0')+' to '+(c.te||'end'):''} · EQ ${['None','High sound','Low sound'][c.eq]}`;
  dlg('Convert audio',`<div class="s-isub" style="margin-bottom:6px">${l.length} file${l.length>1?'s':''} will be converted</div><div class="rn" style="color:var(--text);max-height:none">${esc(sm)}</div>`,'Convert',()=>auGo(l,sm))}
async function auGo(l,sm){
  const c=TPS.audio,ml=AM[c.fmt];
  const body={paths:l.map(e=>e.path),fmt:AF[c.fmt],mode:ml?ml[c.mode]:'',br:BRS[c.br],vq:['low','mid','high'][Math.min(c.br,2)],dep:['auto','16','24','32'][c.dep],sr:[0,22050,44100,48000][c.sr],ch:c.ch,ts:String(c.ts||'').trim(),te:String(c.te||'').trim(),eq:c.eq};
  try{
    const j=await api.start('/api/audio',body);
    await reload();loadInfo();tpr();
    toast(`Audio finished: ${j.done} file${j.done==1?'':'s'} converted`+(j.failed&&j.failed.length?` · ${j.failed.length} failed: ${j.failed[0].error}`:''),4200);
  }catch(e){toast(e.message,5200)}
}

async function apkInst(l){
  const c=TPS.apk,inst=c.inst.trim()||'com.android.vending';if(!l.length)return;
  try{
    const j=await api.start('/api/apk/install',{paths:l.map(e=>e.path),all:!!c.all,grant:!!c.grant,unin:!!c.unin,user:['0','all','current'][c.user],inst});
    await apkMeta();tpr();
    const bad=j.failed||[];
    toast(bad.length?`Installed ${j.done} of ${l.length} · ${bad[0].error}`:l.length>1?`Installed ${l.length} apps · installer ${inst}`:`${j.items[0].name}: ${j.items[0].message} · installer ${inst}`,bad.length?6500:3200);
  }catch(e){toast(e.message,5200)}
}

"""

JS_TGO = r"""async function tgo(){
  const T=TL[TS.k],{its,v,keep}=TS;
  try{
    const j=await api.start('/api/convert',{kind:TS.k,paths:its.map(x=>x.path),opts:T.o.map((o,i)=>o[1][v[i]]),keep:!!keep});
    S.sel.clear();selUI();await reload();
    toast(T.ti+' finished: '+j.done+' file'+(j.done==1?'':'s')+' created'+(j.failed&&j.failed.length?' · '+j.failed.length+' failed: '+j.failed[0].error:''),4200);
  }catch(e){toast(e.message,5200)}
}
"""

JS_BOOT = r"""async function boot(){
  S.tabs=[{p:cleanP(S.pf.def||'/sdcard'),id:1}];S.tid=1;S.act=0;S.sk=null;
  ap();rs();chrome();skel();
  await loadInfo();
  await nav(S.tabs[0].p,1);
  if(S.pf.home&&S.pf.home!='files')goDest(S.pf.home);
}

"""

JS_AFS = r"""/* ---------- androidfs: archive banner, Verify, inode details ---------- */
const afsOf=p=>S.afs&&(p==S.afs||p.startsWith(S.afs+'/'))?S.afs:'';
const afsRootP=p=>!!S.afs&&dn(cleanP(p))==S.afs;
const chrome0=chrome;
chrome=function(){
  chrome0();let b=$('#afsb');
  if(!b){b=document.createElement('div');b.id='afsb';$('#bc').after(b)}
  const c=afsOf(S.p);b.style.display=c?'flex':'none';
  if(c)b.innerHTML=`<i class="fa-solid fa-box-archive"></i><span>${esc(bn(c))} · opened as archive · ${S.afsn||0} partitions · writable overlay</span><button data-a="afschk">Verify</button><button data-go="${esc(dn(c))}">Close</button>`;
};
A.afschk=async()=>{
  const c=afsOf(S.p);if(!c)return;
  bar(1);
  try{
    const j=await api.verify(c);let h='';
    for(const p of j.partitions){
      h+=`<b>${esc(p.name)}</b>: ${p.inodes} inodes, ${p.overlay} in overlay, ${p.problems.length?p.problems.length+' problem(s)':'all metadata match'}<br>`;
      p.problems.slice(0,8).forEach(x=>{h+=`<span style="color:var(--danger)">· ${esc(x)}</span><br>`});
      if(p.problems.length>8)h+=`<span class="s-isub">… and ${p.problems.length-8} more</span><br>`;
    }
    dlg('androidfs.bin · check',`<div class="rn" style="max-height:none;color:var(--text)">${h}</div>`,'OK',()=>{});
  }catch(e){toast(e.message,5200)}finally{bar(0)}
};
const info0=A.info;
A.info=()=>{info0();const it=S.ci;
  if(it&&it.ino!=null){const r=$('#dlg .rn');if(r)r.insertAdjacentHTML('beforeend',`<br><b>Inode</b> ${it.ino} (${it.ov?'overlay':'base image'})<br><b>Owner</b> uid ${esc(it.o)} · gid ${esc(it.g)}`)}};

"""

CSS_EXTRA = """.thw img{width:100%;height:100%;object-fit:cover;display:block}
.thw.ap{opacity:0;transition:opacity .15s}.thw.ap.ok{opacity:1}.thw.ap img{object-fit:contain;padding:2px}
.apic{position:relative;width:38px;height:38px;border-radius:9px;flex:none;margin-right:10px;display:flex;align-items:center;justify-content:center;font-size:1.3rem;color:var(--green);background:var(--surface)}
.apic img{position:absolute;inset:0;width:100%;height:100%;object-fit:contain;padding:2px;border-radius:inherit;background:var(--surface);opacity:0;transition:opacity .15s}.apic img.ok{opacity:1}
.vimg{transition:transform .2s;max-width:100%;max-height:100%}
</style>"""


# --- patch engine and patch list ---

class PatchError(Exception):
    def __init__(self, msg, report=None):
        Exception.__init__(self, msg)
        self.report = report or []


def R(name, old, new):
    return ("replace", name, old, new)


def C(name, start, end, new):
    return ("cut", name, start, end, new)


def X(name, pattern, repl, min_count):
    return ("regex_all", name, pattern, repl, min_count)


def apply_one(html, p):
    kind = p[0]
    if kind == "replace":
        n = html.count(p[2])
        if n != 1:
            raise ValueError("anchor found %d times (expected exactly 1)" % n)
        return html.replace(p[2], p[3])
    if kind == "cut":
        ns, ne = html.count(p[2]), html.count(p[3])
        if ns != 1 or ne != 1:
            raise ValueError("start anchor found %d times, end anchor %d times (expected 1 and 1)" % (ns, ne))
        a, b = html.index(p[2]), html.index(p[3])
        if b <= a:
            raise ValueError("end anchor comes before the start anchor")
        return html[:a] + p[4] + html[b:]
    if kind == "regex_all":
        out, n = re.subn(p[2], p[3], html)
        if n < p[4]:
            raise ValueError("pattern matched %d times (expected at least %d)" % (n, p[4]))
        return out
    raise ValueError("unknown patch kind %r" % kind)


def apply_patches(html, patches=None):
    """Apply every patch in order. All failures are collected and raised together, loudly, by name."""
    report = []
    for p in (PATCHES if patches is None else patches):
        try:
            html = apply_one(html, p)
            report.append((p[1], True, ""))
        except ValueError as e:
            report.append((p[1], False, str(e)))
    bad = [r for r in report if not r[1]]
    if bad:
        raise PatchError("; ".join("patch '%s': %s" % (n, d) for n, _, d in bad), report)
    return html, report


FORBIDDEN_JS = re.compile(r"\b(mockApi|TREE|INITIAL_TREE|INITIAL_MOUNTS|MOUNTS|MOCK_STORAGE|afsBuild|afsSweep|afsMark|cloneTree|"
                          r"findEntry|ensureDirList|uniqueName|mkEntry|copySubtree|removeSubtree|autoMountIfNeeded|walkF|nap|NOW)\b")
VISIBLE_WORDS = re.compile(r"mock|simulat|fake|demo", re.I)
MIGRATION_KEYS = ("fv_mock_pf", "fv_mock_fav")  # old localStorage keys, read once to migrate preferences


def check_html(html):
    """Problems that must not survive patching: fake-layer identifiers and user-visible fake words."""
    problems = []
    for m in FORBIDDEN_JS.finditer(html):
        problems.append("leftover identifier '%s' at offset %d" % (m.group(1), m.start()))
    clean = html
    for k in MIGRATION_KEYS:
        clean = clean.replace(k, "")
    for m in VISIBLE_WORDS.finditer(clean):
        problems.append("leftover word near: %r" % clean[max(0, m.start() - 30):m.end() + 30].replace("\n", " "))
    return problems


PATCHES = [
    # --- S1: titles and user-visible words ---
    R("title", "<title>FileVault · Unified Studio v12 (Mock + androidfs)</title>", "<title>FileVault</title>"),
    R("search placeholder", 'placeholder="Deep search mock files…"', 'placeholder="Search…"'),
    R("sidebar device line", 'id="sbs">FileVault Mock</div>', 'id="sbs">Loading…</div>'),
    R("sidebar lock item", "</i>Reset Demo</div>", "</i>Lock</div>"),
    R("viewer reload title", 'title="Reload from mock storage"', 'title="Reload from disk"'),
    R("viewer download title", 'title="Download mock file"', 'title="Download"'),
    R("extra css", "</style>", CSS_EXTRA),

    # --- S2: delete the fake data layer (tree, mounts, androidfs image builder) ---
    C("fake data layer", "/* ---------- Fake / Mock Filesystem & Fake Metrics ---------- */", "const PF0={", ""),
    R("preference defaults", "keepperm:1,securedel:1,name:'Alex Vance'", "keepperm:1,securedel:0,name:'User'"),

    # --- S8: localStorage keys (one-time migration) ---
    R("prefs key + migration", "let sv={};try{sv=JSON.parse(localStorage.getItem('fv_mock_pf')||'{}')}catch(e){}",
      "try{[['fv_mock_pf','fv_pf'],['fv_mock_fav','fv_fav']].forEach(([o,n])=>{if(localStorage.getItem(n)==null&&localStorage.getItem(o)!=null)localStorage.setItem(n,localStorage.getItem(o))})}catch(e){}\n"
      "let sv={};try{sv=JSON.parse(localStorage.getItem('fv_pf')||'{}')}catch(e){}"),
    R("favorites key (read)", "localStorage.getItem('fv_mock_fav')||'[]'", "localStorage.getItem('fv_fav')||'[]'"),
    R("prefs key (write)", "localStorage.setItem('fv_mock_pf',", "localStorage.setItem('fv_pf',"),
    R("favorites key (write)", "localStorage.setItem('fv_mock_fav',", "localStorage.setItem('fv_fav',"),

    # --- S3: the real api client replaces the mock engine; loadInfo shows the real device (S7) ---
    C("api client", "/* ---------- Mock Backend Engine ---------- */", "async function loadInfo(){", JS_API),
    C("loadInfo", "async function loadInfo(){", "/* ---------- browsing ---------- */", JS_LOADINFO),

    # --- browsing ---
    R("header title", "S.p=='/'?'FileVault (Mock)'", "S.p=='/'?'FileVault'"),
    R("document title", "+' · FileVault Mock'", "+' · FileVault'"),
    C("real thumbnails", "const th=(S.pf.thumbs&&it.t=='image'&&!it.d)?", "return`<div class=\"fi\" data-i=\"${i}\" style=\"animation-delay:", JS_THUMB),
    R("empty folder text", "'Empty mock folder'", "'Empty folder'"),
    R("nav keeps archive info", "S.p=j.path;S.tabs[S.act].p=j.path;S.items=j.items;S.sres=null;",
      "S.p=j.path;S.tabs[S.act].p=j.path;S.items=j.items;S.sres=null;S.afs=j.afs||'';S.afsn=j.afs_parts||0;"),
    R("reload keeps archive info", "S.items=j.items;S.err=null;S.sres=null;", "S.items=j.items;S.err=null;S.sres=null;S.afs=j.afs||'';S.afsn=j.afs_parts||0;"),
    C("search with abort (S11)", "async function doSearch(q){", "const side=o=>", JS_SEARCH),
    R("mut reports partial failures", "try{j=await fn();if(okmsg)toast(typeof okmsg=='function'?okmsg(j):okmsg)}catch(e){toast(e.message,5200)}",
      "try{j=await fn();if(j&&j.failed&&j.failed.length)toast((j.done||0)+' done, '+j.failed.length+' failed: '+j.failed[0].error,6500);else if(okmsg)toast(typeof okmsg=='function'?okmsg(j):okmsg)}catch(e){toast(e.message,5200)}"),
    R("new dialog titles", "fold?'New Mock Folder':'Create Mock Item'", "fold?'New Folder':'Create Item'"),
    R("new toasts", "f?'Mock file created':'Mock folder created'", "f?'File created':'Folder created'"),
    C("delete dialog", "function del(a){", "function gotoDlg(){", JS_DEL),

    # --- permissions ---
    R("perm warning", "'Warning: world-writable mode simulated'", "'Warning: world-writable mode'"),
    R("perm fake progress", "$('#pg').style.display='block';pb.style.width='100%';", "$('#pg').style.display='none';"),
    R("perm status", "st.textContent='Simulated permission check passed';", "st.textContent='Applying permissions…';"),
    R("perm toast", "toast('Mock permissions set to '", "toast('Permissions set to '"),
    R("batch perm scope text", "'Every mock item directly inside '", "'Every item directly inside '"),
    R("batch perm fake progress", "$('#bpg').style.display='block';$('#bpg i').style.width='100%';", ""),
    R("batch perm toast", "toast('Mock permissions updated on '+j.done+(j.done==1?' item':' items'));",
      "toast('Permissions updated on '+j.done+(j.done==1?' item':' items')+(j.failed&&j.failed.length?' · '+j.failed.length+' failed: '+j.failed[0].error:''),j.failed&&j.failed.length?6000:2200);"),

    # --- S6: partitions dialog ---
    R("mounts load errors", "const j=await mockApi.mounts();", "let j;try{j=await api.mounts()}catch(e){box.textContent=e.message;return}"),
    R("mounts heading", "Simulated mount table · ", "Mount table · "),
    R("mounts overlay label", "' · Mock Overlay'", "' · Overlay'"),
    R("mounts title", "dlg('Partitions (Simulated)'", "dlg('Partitions'"),

    # --- batch rename (S4) ---
    R("batch section comment", "/* Batch Rename & APK Metadata Simulator */", "/* Batch Rename & APK names */"),
    R("batch sort texts", "h:'Moves every mock file into a folder named after its extension.',kind:'sort',danger:'Move the listed mock files into extension folders?'",
      "h:'Moves every file into a folder named after its extension.',kind:'sort',danger:'Move the listed files into extension folders?'"),
    R("batch content text", "h:'Search, add, replace or delete text inside mock text files.'",
      "h:'Search, add, replace or delete text inside text files. Originals are backed up first.'"),
    R("batch apk text", "l:'APK smart rename (Mock)',h:'Uses simulated AXML/ARSC metadata for mock .apk entries.'",
      "l:'APK smart rename',h:'Names each app file after its real app name, package and version.'"),
    X("sanitize helper name", r"sanitizeMock", "sanitizeName", 1),
    C("apk name helper", "function apkMockName(info,p){", "function bFields(){", JS_APKNAME),
    R("batch count text", "'No matching mock items'", "'No matching items'"),
    R("batch summary matches", "${r.matches} match(es) in mock text", "${r.matches} match(es)"),
    R("batch summary changed", "${r.changed} mock file(s) will change", "${r.changed} file(s) will change"),
    C("batch preview and apply", "async function bPreview(){", "function brn(){", JS_BATCH),

    # --- settings screen ---
    R("setting thumbs", "'Simulated image preview badges'", "'Preview images in the file list'"),
    R("setting autoplay", "'Simulated playback state'", "'Start audio and video as soon as the viewer opens'"),
    R("setting wrap", "'Wrap long lines in mock editor'", "'Wrap long lines in the editor'"),
    R("setting group", "['System (Simulated)']", "['System']"),
    R("setting keepperm", "'Simulated metadata preservation'", "'Copy and move keep the original owner and mode'"),
    R("setting securedel", "'Simulated random-wipe + readback'", "'Overwrite files with random data before deleting them'"),
    R("setting automount", "'Simulated read-write remount'", "'Remount system partitions read-write automatically before a change'"),
    R("setting overlay", "'Simulated writable overlay on RO mounts'", "'Use a writable overlay when a partition cannot be remounted (EROFS)'"),
    R("setting partitions", "['act','mounts','Partitions (mock mount manager)']", "['act','mounts','Partitions']"),
    R("setting reset", "['act','reset','Reset All Settings & Mock Tree']", "['act','reset','Reset all settings']"),
    R("setting action texts", "k=='reset'?'Restore settings and initial fake folders/files':k=='mounts'?'Inspect or toggle simulated mount states':'Refresh mock image badges'",
      "k=='reset'?'Restore the default look and behavior (your files are not touched)':k=='mounts'?'Inspect or change the real mount states':'Delete cached thumbnails'"),

    # --- download, viewer, upload (S4) ---
    C("download", "function dl(a){", "/* ---------- Mock Viewer & Editor ---------- */", JS_DL),
    C("viewer, editor, upload", "/* ---------- Mock Viewer & Editor ---------- */", "const A={", JS_VIEWER),

    # --- action table ---
    R("seg hold toast", "toast('Press and hold a mock item to open its menu')", "toast('Press and hold an item to open its menu')"),
    C("settings actions", "act:el=>el.dataset.k=='mounts'?openMounts()", "up:()=>nav(dn(S.p)),", JS_ACT),
    R("copy path toast", "toast('Mock path copied')", "toast('Path copied')"),
    R("zip toast", "'Created mock archive '", "'Created archive '"),
    R("paste result", "()=>(c.cut?'Moved ':'Pasted ')+n+' mock item(s)').then(j=>{if(!c.cut||(j&&j.ok)){S.cb=null;$('#pf').classList.remove('on')}})",
      "()=>(c.cut?'Moved ':'Pasted ')+n+(n==1?' item':' items')).then(j=>{if(!j)return;if(j.failed&&j.failed.length){c.paths=j.failed.map(f=>f.path);return}S.cb=null;$('#pf').classList.remove('on')})"),
    R("properties title", "dlg('Properties (Mock)'", "dlg('Properties'"),
    R("properties bytes", "' mock bytes)'", "' bytes)'"),
    R("lock action", "lock:()=>A.act({dataset:{k:'reset'}})", "lock:()=>api.call('POST','/api/logout',{}).finally(()=>location.replace('/'))"),
    R("image tools target", "const a=$('#vwb .mock-svg-art');if(a)", "const a=$('#vwb img');if(a)"),

    # --- tools: photos, audio, APK, converters (S4) ---
    R("remove nap", "const nap=ms=>new Promise(r=>setTimeout(r,ms));", ""),
    C("tool file lists", "const walkF=(root,m)=>{", "const tSg=(t,k,L)=>", JS_SCAN),
    R("apk row badge", "</div></div><i class=\"fa-brands fa-android\" style=\"color:var(--green)\"></i></div>`}).join('')",
      "</div></div></div><span class=\"s-isub\" style=\"white-space:nowrap\">${apkAct(a)}</span></div>`}).join('')"),
    R("apk footer", "· root install (simulated)", "· root install"),
    R("tool open scans", "function tpOpen(t){S.cur=t;tpr();$('#tp').classList.add('on')}", "function tpOpen(t){S.cur=t;tpr();$('#tp').classList.add('on');tpScan(t,1)}"),
    C("tool runners", "async function phRun(){", "Object.assign(A,{", JS_RUNNERS),
    R("photo scope rescans", "tp:el=>{TPS[el.dataset.t][el.dataset.k]=+el.dataset.v;tpr()},",
      "tp:el=>{TPS[el.dataset.t][el.dataset.k]=+el.dataset.v;tpr();if(el.dataset.t=='photos'&&el.dataset.k=='sc')tpScan('photos',1)},"),
    C("converter dialog action", "async function tgo(){", "let IM={z:1,r:0,fx:1};", JS_TGO),

    # --- S9 boot and S5 androidfs runtime ---
    C("boot", "async function boot(){", "/* ---------- androidfs runtime: archive behaviour, guards, overlay inodes ---------- */", JS_BOOT),
    C("androidfs runtime", "/* ---------- androidfs runtime: archive behaviour, guards, overlay inodes ---------- */", "window.addEventListener('load',faCheck);", JS_AFS),

    # --- last: scrub what is left ---
    X("api call sites", r"mockApi\.", "api.", 8),
    X("css media art", r"mock-svg-art", "media-art", 1),
    X("css media box", r"mock-media-box", "media-box", 1),
    X("css media bar", r"mock-sim-bar", "media-bar", 1),

    # --- app icons: Files list, settings, APK manager ---
    R("app file types", "sheet:'xlsx xls ods',apk:'apk apks xapk'}", "sheet:'xlsx xls ods',apk:'apk apks apkm xapk xpk apkx'}"),
    R("app icon preference", "sort:'name',thumbs:1,hid:0,", "sort:'name',thumbs:1,appic:1,hid:0,"),
    R("app icon kind", "const prep=it=>{it.t=it.afs?'afs':it.d?'folder':typeOf(it.n);it.s=it.d?'Folder':hs(it.b);return it};", JS_APPKIND),
    R("app icon setting", "['tgl','thumbs','Show Thumbnails','Preview images in the file list'],",
      "['tgl','thumbs','Show Thumbnails','Preview images in the file list'],\n['tgl','appic','App Icons','Show the real icon of APK files and app folders'],"),
    R("apk row icon", "data-a=\"apki\" data-i=\"${i}\"><div><div class=\"s-itl\">",
      "data-a=\"apki\" data-i=\"${i}\"><div style=\"display:flex;align-items:center;min-width:0\">${apIc(e)}<div><div class=\"s-itl\">"),
]


# --- self-test (python AnTool.py --selftest) ---

class SelfTest:
    def __init__(self):
        self.n = 0
        self.fails = 0

    def check(self, name, cond, detail=""):
        self.n += 1
        if not cond:
            self.fails += 1
        print("%s  %s%s" % ("PASS" if cond else "FAIL", name, ("  [%s]" % detail) if (detail and not cond) else ""))

    def raises(self, name, fn, status=None, text=None):
        try:
            fn()
        except ApiError as e:
            self.check(name, (status is None or e.status == status) and (text is None or text in e.msg), "got %d %r" % (e.status, e.msg))
            return
        except Exception as e:  # noqa
            self.check(name, False, "wrong exception %r" % e)
            return
        self.check(name, False, "no error raised")


def t_paths(t):
    t.check("clean_path collapses and resolves", clean_path("//a///b/../c/./d/") == "/a/c/d")
    t.check("clean_path root and escape", clean_path("/") == "/" and clean_path("/../..") == "/")
    t.raises("clean_path rejects relative", lambda: clean_path("a/b"))
    t.raises("clean_path rejects NUL", lambda: clean_path("/a\0b"))
    t.check("valid_name accepts normal", valid_name("my file (1).txt") == "my file (1).txt")
    for bad in ("", ".", "..", "a/b", "a\0b", "x" * 256):
        t.raises("valid_name rejects %r" % bad[:12], lambda b=bad: valid_name(b))
    t.check("valid_name 255 bytes ok", valid_name("x" * 255) == "x" * 255)


def t_unique(t):
    ex = lambda names: (lambda n: n in names)
    t.check("unique file", unique_name(ex({"a.txt"}), "a.txt") == "a (1).txt")
    t.check("unique file second", unique_name(ex({"a.txt", "a (1).txt"}), "a.txt") == "a (2).txt")
    t.check("unique folder keeps dots", unique_name(ex({"x.y"}), "x.y", True) == "x.y (1)")
    t.check("unique dotfile", unique_name(ex({".bashrc"}), ".bashrc") == ".bashrc (1)")
    t.check("unique dotfile with ext", unique_name(ex({".a.b"}), ".a.b") == ".a (1).b")
    t.check("unique no extension", unique_name(ex({"README"}), "README") == "README (1)")
    t.check("unique free name unchanged", unique_name(ex(set()), "new.txt") == "new.txt")
    # the shell helper u() must agree with the Python rule
    d = tempfile.mkdtemp()
    try:
        for n in ("a.txt", "a (1).txt", ".bashrc", "x.y", "README"):
            os.makedirs(os.path.join(d, n)) if n == "x.y" else open(os.path.join(d, n), "w").close()
        for name, want in (("a.txt", "a (2).txt"), (".bashrc", ".bashrc (1)"), ("x.y", "x.y (1)"), ("README", "README (1)")):
            src = os.path.join(d, name)
            r = subprocess.run(["sh", "-c", SH_FUNCS + 'u "$1" "$2" "$3"', "sh", d, name, src], stdout=subprocess.PIPE)
            t.check("shell u() matches python for %s" % name, r.stdout.decode().strip() == os.path.join(d, want), r.stdout.decode())
    finally:
        shutil.rmtree(d, ignore_errors=True)


def t_modes(t):
    t.check("mode octal 755", parse_mode_spec("755") == 0o755)
    t.check("mode octal 0644", parse_mode_spec("0644") == 0o644)
    t.check("mode octal 1777", parse_mode_spec("1777") == 0o1777)
    t.check("mode a+x", parse_mode_spec("a+x", 0o644) == 0o755)
    t.check("mode +x means a+x", parse_mode_spec("+x", 0o600) == 0o711)
    t.check("mode u+rwX file", parse_mode_spec("u+rwX,go-w", 0o644, False) == 0o644)
    t.check("mode u+rwX,go-w dir", parse_mode_spec("u+rwX,go-w", 0o777, True) == 0o755)
    t.check("mode X on executable file", parse_mode_spec("a+X", 0o744, False) == 0o755)
    t.check("mode = clears class", parse_mode_spec("u=rw,go=r", 0o777) == 0o644)
    t.check("mode setuid", parse_mode_spec("u+s", 0o755) == 0o4755)
    t.raises("mode rejects garbage", lambda: parse_mode_spec("9z"))
    t.check("owner variants", [parse_owner(x) for x in ("root:root", "0:0", "u0_a142", "")] == ["root:root", "0:0", "u0_a142", ""])
    t.raises("owner rejects shell chars", lambda: parse_owner("a;rm -rf /"))


def t_stat_parse(t):
    text = ("644|-rw-r--r--|root|root|12|1700000000|regular file|/d/a\nb.txt\n"
            "755|drwxr-xr-x|root|shell|4096|1700000001|directory|/d/we|ird\n"
            "777|lrwxrwxrwx|root|root|3|1700000002|symbolic link|/d/lnk\n")
    recs = parse_stat_records(text)
    ents = [RootFS.entry(r) for r in recs]
    t.check("stat parse record count", len(recs) == 3, str(len(recs)))
    t.check("stat parse newline in name", ents[0]["path"] == "/d/a\nb.txt" and ents[0]["n"] == "a\nb.txt")
    t.check("stat parse pipe in name", ents[1]["path"] == "/d/we|ird" and ents[1]["d"] == 1)
    t.check("stat parse fields", ents[0]["mode"] == 0o644 and ents[0]["b"] == 12 and ents[0]["o"] == "root" and ents[0]["perm"] == "-rw-r--r--")
    t.check("stat parse symlink flagged", ents[2].get("_link") == 1)
    t.check("stat parse empty output", parse_stat_records("") == [])


def t_children(t):
    p = spawn(["sleep", "30"])
    q_ = spawn(["sh", "-c", "sleep 30 & wait"])
    kill_all_children()
    p.wait(timeout=5)
    q_.wait(timeout=5)
    t.check("kill_all_children stops child processes and their process groups", p.returncode is not None and q_.returncode is not None)
    reap(p)
    reap(q_)


def t_range(t):
    t.check("range a-b", parse_range("bytes=0-9", 100) == (0, 9))
    t.check("range a-", parse_range("bytes=90-", 100) == (90, 99))
    t.check("range -n", parse_range("bytes=-10", 100) == (90, 99))
    t.check("range clipped end", parse_range("bytes=50-1000", 100) == (50, 99))
    t.check("range absent", parse_range(None, 100) is None)
    for bad in ("bytes=100-", "bytes=5-2", "garbage", "bytes=-0", "bytes=-"):
        t.raises("range invalid %r" % bad, lambda b=bad: parse_range(b, 100), 416)


def t_mounts(t):
    sample = ("24 1 8:1 / / ro,relatime shared:1 - erofs /dev/block/dm-0 ro\n"
              "30 24 8:2 / /system ro,relatime - erofs /dev/block/dm-1 ro\n"
              "40 24 8:3 / /data rw,noatime - f2fs /dev/block/dm-9 rw,lazytime\n"
              "50 24 0:5 / /storage/emulated rw,nosuid - fuse /dev/fuse rw,user_id=0\n"
              "60 30 0:6 / /system/my\\040dir rw - overlay overlay rw,lowerdir=/a,upperdir=/data/adb/fv_overlay/x/upper\n")
    rows = parse_mountinfo(sample)
    t.check("mountinfo rows", len(rows) == 5)
    t.check("mountinfo ro flags", rows[0]["ro"] and rows[1]["ro"] and not rows[2]["ro"])
    t.check("mountinfo escaped mount point", rows[4]["mp"] == "/system/my dir")
    t.check("mountinfo our overlay detected", is_our_overlay(rows[4]) and not is_our_overlay(rows[1]))


def t_save_zip(t, tmp):
    p = os.path.join(tmp, "save.txt")
    with open(p, "w") as f:
        f.write("old")
    os.chmod(p, 0o640)
    how = write_atomic(Cx(), p, b"new content")
    t.check("atomic save content", open(p, "rb").read() == b"new content" and how == "atomic replace", how)
    t.check("atomic save keeps mode", stat.S_IMODE(os.stat(p).st_mode) == 0o640)
    t.check("no temp file left", not [n for n in os.listdir(tmp) if n.startswith(".fv_new_")])
    root = os.path.join(tmp, "ziproot")
    os.makedirs(os.path.join(root, "empty"))
    os.makedirs(os.path.join(root, "sub"))
    with open(os.path.join(root, "sub", "run.sh"), "w") as f:
        f.write("#!/bin/sh\necho hi\n")
    os.chmod(os.path.join(root, "sub", "run.sh"), 0o755)
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", zipfile.ZIP_DEFLATED) as zf:
        zip_items(zf, [root])
    with zipfile.ZipFile(io.BytesIO(buf.getvalue())) as zf:
        names = set(zf.namelist())
        t.check("zip keeps folder structure", {"ziproot/", "ziproot/empty/", "ziproot/sub/", "ziproot/sub/run.sh"} <= names, str(names))
        zi = zf.getinfo("ziproot/sub/run.sh")
        t.check("zip keeps unix mode", (zi.external_attr >> 16) & 0o777 == 0o755)
        t.check("zip round trip content", zf.read("ziproot/sub/run.sh") == b"#!/bin/sh\necho hi\n")
    unseek = io.BytesIO()
    zs = zipfile.ZipFile(SockStream(unseek), "w", zipfile.ZIP_DEFLATED)
    zip_items(zs, [root])
    zs.close()
    with zipfile.ZipFile(io.BytesIO(unseek.getvalue())) as zf:
        t.check("streamed (unseekable) zip is valid", zf.testzip() is None and "ziproot/sub/run.sh" in zf.namelist())


def t_limiter(t):
    saved = (dict(Limiter._ip), list(Limiter._g))
    Limiter._ip.clear()
    Limiter._g[:] = [0, 0.0]
    try:
        for _ in range(4):
            Limiter.fail("1.1.1.1")
        t.check("limiter: no lock before 5 failures", Limiter.locked("1.1.1.1") == 0)
        Limiter.fail("1.1.1.1")
        t.check("limiter: 5th failure locks ~30 s", 29 <= Limiter.locked("1.1.1.1") <= 31, str(Limiter.locked("1.1.1.1")))
        for _ in range(5):
            Limiter.fail("1.1.1.1")
        t.check("limiter: 10th failure locks ~60 s", 59 <= Limiter.locked("1.1.1.1") <= 61, str(Limiter.locked("1.1.1.1")))
        delays = [Limiter.fail("2.2.2.2") for _ in range(6)]
        t.check("limiter: failure delay is min(fails,5)*0.4 s", [round(x, 1) for x in delays] == [0.4, 0.8, 1.2, 1.6, 2.0, 2.0], str(delays))
        Limiter.ok("1.1.1.1")
        t.check("limiter: success clears the IP", Limiter.locked("1.1.1.1") == 0 or Limiter._g[1] > time.time())
        Limiter._ip.clear()
        Limiter._g[:] = [0, 0.0]
        for i in range(25):
            Limiter.fail("9.9.9.%d" % i)
        t.check("limiter: 25th failure locks everyone ~120 s", 118 <= Limiter.locked("8.8.8.8") <= 121, str(Limiter.locked("8.8.8.8")))
    finally:
        Limiter._ip.clear()
        Limiter._ip.update(saved[0])
        Limiter._g[:] = saved[1]


def build_afs_image(adir):
    """A tiny androidfs: partition ROOT with /etc/hosts and /hello.txt in readonly.bin."""
    pdir = os.path.join(adir, "ROOT")
    os.makedirs(pdir)
    open(os.path.join(adir, AFS_NAME), "wb").close()

    def dirblock(entries):
        return b"".join(struct.pack("<I", len(n.encode()) + 1) + n.encode() + b"\0" + struct.pack("<Q", c) for n, c in entries)

    blobs = [dirblock([("etc", 1), ("hello.txt", 2)]), dirblock([("hosts", 3)]), b"hi\n", b"127.0.0.1 localhost\n"]
    modes = [0o40755, 0o40755, 0o100644, 0o100644]
    body, offs = b"\0" * 64, []
    for b in blobs:
        offs.append(len(body))
        body += b
    table = b"".join(struct.pack("<13I", modes[i], 0, 0, 1, 1700000000, 1700000000, 1700000000, 1700000000, 0, len(blobs[i]),
                                 offs[i], zlib.crc32(blobs[i]) & 0xFFFFFFFF, 0) for i in range(4))
    header = struct.pack("<16I", MAGIC_RO, len(body), 4, 0, 0, 0, 52, 0, 0, 0, 0, 0, 0, 0, 0, 0)
    with open(os.path.join(pdir, "readonly.bin"), "wb") as f:
        f.write(header + body[64:] + table)
    with open(os.path.join(pdir, "superblock.bin"), "wb") as f:
        f.write(struct.pack("<4sIII", b"BPUS", 16, 4, 0))
    return os.path.join(adir, AFS_NAME)


def build_data_partition(adir, name="data"):
    """A data partition like the ones in real backups: no readonly.bin, folders and attributes in fscache.bin.
    /app (inode 1) holds a.txt (inode 2) and sub (inode 3); sub holds deep.txt (inode 4). File bytes are in
    overlay blocks. Inode 5 is a folder that nothing links to (an orphan). Child ids carry flag bits in the
    high 32 bits, like the real index."""
    pdir = os.path.join(adir, name)
    os.makedirs(pdir)

    def fsdir(entries, flags=0):
        return b"".join(struct.pack("<QI", (flags << 32) | c, len(n.encode()) + 1) + n.encode() + b"\0" for n, c in entries)

    def record(ino, mode, uid, gid, size, entries):
        fixed = bytearray(0x44)
        struct.pack_into("<I", fixed, 4, ino)
        struct.pack_into("<Q", fixed, 0x0C, size)
        struct.pack_into("<4I", fixed, 0x14, mode, uid, gid, 1)
        struct.pack_into("<3I", fixed, 0x24, 1700000001, 1700000002, 1700000003)
        return struct.pack("<IIQ", 0, 16 + len(fixed) + len(entries), 0) + bytes(fixed) + entries

    recs = {0: (0o40771, 1000, 1000, 0, fsdir([("app", 1)], 4)), 1: (0o40755, 1000, 1000, 0, fsdir([("a.txt", 2), ("sub", 3)], 8)),
            2: (0o100644, 1000, 1000, 5, b""), 3: (0o40700, 1000, 1000, 0, fsdir([("deep.txt", 4)])),
            4: (0o100600, 1001, 1001, 7, b""), 5: (0o40755, 0, 0, 0, fsdir([("lost.txt", 6)])), 6: (0o100644, 0, 0, 4, b"")}
    count = 8
    table_end = 64 + 4 * count
    ptrs, body = [0] * count, b""
    for ino, rec in recs.items():
        raw = record(ino, *rec)
        ptrs[ino] = table_end + len(body) + 16        # pointer = first byte after the 16-byte record header
        body += raw
    head = struct.pack("<16I", MAGIC_RO, 64, 0, 0, table_end, *([0] * 11))
    with open(os.path.join(pdir, "fscache.bin"), "wb") as f:
        f.write(head + struct.pack("<%dI" % count, *ptrs) + body)
    with open(os.path.join(pdir, "superblock.bin"), "wb") as f:
        f.write(struct.pack("<4sIII", b"BPUS", 16, 2, 0))     # stale counter on purpose: ids up to 6 exist
    for ino, data in ((2, b"hello"), (4, b"secret!"), (6, b"lost")):
        bp = os.path.join(pdir, "%08x" % (ino >> 12), "%08x" % ino)
        os.makedirs(os.path.dirname(bp), exist_ok=True)
        with open(bp, "wb") as f:
            f.write(data)
    return pdir


def t_afs_data(t, tmp):
    adir = os.path.join(tmp, "afsdata")
    os.makedirs(adir)
    open(os.path.join(adir, AFS_NAME), "wb").close()
    build_data_partition(adir)
    apath = os.path.join(adir, AFS_NAME)
    cx = Cx()
    t.check("partition with only fscache.bin and superblock.bin is found", archive_partitions(adir) == ["data"])
    root = {i["n"]: i for i in api_list(apath + "/data")["items"]}
    t.check("data partition root lists its folder from fscache.bin", "app" in root and root["app"]["d"] == 1, str(root))
    app = {i["n"]: i for i in api_list(apath + "/data/app")["items"]}
    t.check("child ids with flag bits in the high half still resolve", set(app) == {"a.txt", "sub"} and app["a.txt"]["ino"] == 2, str(app))
    t.check("owner, mode and size come from fscache.bin", app["sub"]["d"] == 1 and app["sub"]["mode"] == 0o700 and app["sub"]["o"] == "1000"
            and app["a.txt"]["b"] == 5 and app["a.txt"]["m"] == 1700000002, str(app))
    t.check("nested folder and file read", api_read(apath + "/data/app/sub/deep.txt")["content"] == "secret!")
    probs = api_afs_verify(apath)["partitions"][0]["problems"]
    t.check("verify walks the data partition and flags only the stale superblock counter", len(probs) == 1 and "superblock" in probs[0], str(probs))
    lost = {i["n"] for i in api_list(apath + "/data/" + ORPHANS)["items"]}
    t.check("unlinked folder shows under @orphans", "00000005" in lost and "00000001" not in lost, str(lost))
    t.check("orphan contents can be read", api_read(apath + "/data/" + ORPHANS + "/00000005/lost.txt")["content"] == "lost")
    api_touch(cx, apath + "/data/app", "new.txt")
    made = {i["n"]: i for i in api_list(apath + "/data/app")["items"]}["new.txt"]
    t.check("new inode never reuses an id that exists in fscache.bin or the overlay (stale superblock)", made["ino"] >= 7, str(made))
    api_delete(cx, [apath + "/data/app/a.txt"])
    t.check("delete hides a name that fscache.bin still lists", {i["n"] for i in api_list(apath + "/data/app")["items"]} == {"sub", "new.txt"})
    api_rename(cx, apath + "/data/app/sub", "sub2")
    t.check("rename of an fscache-only folder keeps its content", api_read(apath + "/data/app/sub2/deep.txt")["content"] == "secret!"
            and "sub" not in {i["n"] for i in api_list(apath + "/data/app")["items"]})
    api_touch(cx, apath + "/data/app", "a.txt")
    t.check("a deleted name can be created again", {i["n"] for i in api_list(apath + "/data/app")["items"]} == {"sub2", "new.txt", "a.txt"})
    t.check("hidden names are stored in the shared state file", os.path.isfile(os.path.join(adir, "data", STATE_FILE)))
    t.raises("lost top-level items cannot be deleted in place", lambda: delete_path(cx, apath + "/data/" + ORPHANS + "/00000005"), None, "lost item")
    res = api_chmod(cx, apath + "/data/app/sub2/deep.txt", "640", False, "")
    t.check("chmod on an fscache-only inode keeps owner", res["item"]["mode"] == 0o640 and res["item"]["o"] == "1001", str(res["item"]))
    # an empty placeholder block must not hide data that is still in readonly.bin
    adir2 = os.path.join(tmp, "afsplace")
    os.makedirs(adir2)
    build_afs_image(adir2)
    part = Part("ROOT", adir2)
    bp = part.bpath(2)
    os.makedirs(os.path.dirname(bp), exist_ok=True)
    open(bp, "wb").close()
    t.check("empty placeholder block falls back to readonly.bin data", part.read_all(2) == b"hi\n" and part.info(2)["size"] == 3)
    part.write_inode(2, b"", part.info(2))
    t.check("a block emptied on purpose (metadata size 0) stays empty", part.read_all(2) == b"" and part.info(2)["size"] == 0)
    api_save(cx, os.path.join(adir2, AFS_NAME) + "/ROOT/hello.txt", "", "utf-8")
    t.check("saving an empty file over a base file works", api_read(os.path.join(adir2, AFS_NAME) + "/ROOT/hello.txt")["content"] == "")


def t_afs(t, tmp):
    adir = os.path.join(tmp, "afs")
    os.makedirs(adir)
    apath = build_afs_image(adir)
    ro = os.path.join(adir, "ROOT", "readonly.bin")
    ro_hash = hashlib.sha1(open(ro, "rb").read()).hexdigest()
    cx = Cx()
    t.check("androidfs detected", arch_of(apath + "/ROOT", True) is not None and arch_of(apath) is None)
    top = api_list(apath)
    t.check("androidfs lists partitions", [i["n"] for i in top["items"]] == ["ROOT"] and top["afs"] == apath, str(top["items"]))
    root = api_list(apath + "/ROOT")
    names = {i["n"]: i for i in root["items"]}
    t.check("androidfs lists inner entries", set(names) == {"etc", "hello.txt"} and names["etc"]["d"] == 1)
    t.check("androidfs entry fields", names["hello.txt"]["ino"] == 2 and names["hello.txt"]["ov"] == 0 and names["hello.txt"]["o"] == "0")
    t.check("androidfs read", api_read(apath + "/ROOT/hello.txt")["content"] == "hi\n")
    api_touch(cx, apath + "/ROOT", "new.txt")
    made = {i["n"]: i for i in api_list(apath + "/ROOT")["items"]}["new.txt"]
    t.check("androidfs touch creates an overlay inode above the base image", made["ov"] == 1 and made["ino"] >= 4, str(made))
    t.raises("androidfs rejects duplicate", lambda: api_touch(cx, apath + "/ROOT", "new.txt"), 409)
    api_save(cx, apath + "/ROOT/new.txt", "overlay data", "utf-8")
    t.check("androidfs save and read back", api_read(apath + "/ROOT/new.txt")["content"] == "overlay data")
    api_mkdir(cx, apath + "/ROOT/etc", "sub")
    t.check("androidfs mkdir", any(i["n"] == "sub" and i["d"] for i in api_list(apath + "/ROOT/etc")["items"]))
    api_rename(cx, apath + "/ROOT/new.txt", "renamed.txt")
    t.check("androidfs rename", {i["n"] for i in api_list(apath + "/ROOT")["items"]} - {ORPHANS} == {"etc", "hello.txt", "renamed.txt"})
    res = api_chmod(cx, apath + "/ROOT/renamed.txt", "600", False, "1000:1001")
    t.check("androidfs chmod/chown", res["item"]["mode"] == 0o600 and res["item"]["o"] == "1000" and res["item"]["g"] == "1001")
    t.raises("androidfs owner must be numeric", lambda: api_chmod(cx, apath + "/ROOT/renamed.txt", "600", False, "root"), None, "numeric")
    t.raises("androidfs partition root cannot be renamed", lambda: api_rename(cx, apath + "/ROOT", "x"), None, "partition root")
    t.raises("androidfs partition root cannot be deleted", lambda: delete_path(cx, apath + "/ROOT"), None, "partition root")
    dup = api_duplicate(cx, apath + "/ROOT/hello.txt")
    t.check("androidfs duplicate copies data", api_read(dup["path"])["content"] == "hi\n" and dup["name"] == "hello copy.txt", dup["name"])
    out = os.path.join(tmp, "from_afs")
    os.makedirs(out)
    transfer_one(cx, apath + "/ROOT/etc/hosts", out)
    t.check("androidfs copy out to real folder", open(os.path.join(out, "hosts")).read() == "127.0.0.1 localhost\n")
    transfer_one(cx, os.path.join(out, "hosts"), apath + "/ROOT/etc")
    t.check("androidfs copy in from real folder", {i["n"] for i in api_list(apath + "/ROOT/etc")["items"]} >= {"hosts", "hosts (1)", "sub"})
    api_delete(cx, [apath + "/ROOT/renamed.txt"])
    t.check("androidfs delete", "renamed.txt" not in {i["n"] for i in api_list(apath + "/ROOT")["items"]})
    rep = api_afs_verify(apath)["partitions"][0]
    t.check("androidfs verify is clean", rep["problems"] == [], str(rep["problems"]))
    t.check("androidfs verify counts", rep["inodes"] >= 6 and rep["overlay"] >= 3, str(rep))
    t.check("androidfs never writes readonly.bin", hashlib.sha1(open(ro, "rb").read()).hexdigest() == ro_hash)
    part = get_part(adir, "ROOT")
    blocks = [part.bpath(i) for i in range(part.N, part.sb_next()) if part.has_block(i) and part.info(i, False)["size"] > 0]
    with open(blocks[0], "ab") as f:
        f.write(b"X")
    problems = api_afs_verify(apath)["partitions"][0]["problems"]
    t.check("androidfs verify reports a corrupted block", len(problems) >= 1 and "differs" in problems[0], str(problems))
    t.check("androidfs mounts rows", any(r["fs"].startswith("androidfs (") for r in archive_mount_rows()))
    os.makedirs(os.path.join(adir, "cache"))
    with open(os.path.join(adir, "cache", "superblock.bin"), "wb") as f:
        f.write(struct.pack("<4sIII", b"BPUS", 16, 0, 0))
    t.check("pure-overlay partition appears after ROOT", [i["n"] for i in api_list(apath)["items"]] == ["ROOT", "cache"])
    api_touch(cx, apath + "/cache", "first.txt")
    got = {i["n"]: i for i in api_list(apath + "/cache")["items"]}
    t.check("pure-overlay partition never reuses the root inode", got["first.txt"]["ino"] >= 1, str(got))


def t_axml(t):
    def pool(strings):
        data, offs = b"", []
        for s in strings:
            offs.append(len(data))
            data += struct.pack("<H", len(s)) + s.encode("utf-16-le") + b"\0\0"
        while len(data) % 4:
            data += b"\0"
        hs = 28
        return struct.pack("<HHIIIIII", 1, hs, hs + 4 * len(strings) + len(data), len(strings), 0, 0, hs + 4 * len(strings), 0) \
            + b"".join(struct.pack("<I", o) for o in offs) + data

    def start(name, attrs):
        ext = struct.pack("<IIHHHHHH", 0xFFFFFFFF, name, 20, 20, len(attrs), 0, 0, 0)
        at = b"".join(struct.pack("<IIIHBBI", 0xFFFFFFFF, n, raw, 8, 0, dt, data) for n, raw, dt, data in attrs)
        return struct.pack("<HHIII", 0x0102, 16, 16 + len(ext) + len(at), 1, 0xFFFFFFFF) + ext + at

    strings = ["label", "versionCode", "versionName", "package", "manifest", "application", "com.example.app", "2.5.1", "My Test App"]
    resmap = struct.pack("<HHI", 0x0180, 8, 8 + 12) + struct.pack("<III", 0x01010001, 0x0101021B, 0x0101021C)
    chunks = (pool(strings) + resmap
              + start(4, [(3, 6, 3, 6), (1, 0xFFFFFFFF, 0x10, 25), (2, 7, 3, 7)])
              + start(5, [(0, 8, 3, 8)]))
    data = struct.pack("<HHI", 3, 8, 8 + len(chunks)) + chunks
    info = manifest_info(data)
    t.check("AXML manifest attributes", info == {"app_name": "My Test App", "package": "com.example.app", "version_name": "2.5.1", "version_code": "25"}, str(info))
    for label, junk in (("short input", b"nope"), ("wrong magic", b"\x00" * 8)):
        try:
            parse_axml(junk)
            t.check("AXML rejects %s" % label, False)
        except ValueError:
            t.check("AXML rejects %s" % label, True)


def t_arsc(t):
    vals = pool_bytes(["Hello Label"])
    entry = struct.pack("<HHI", 8, 0, 0) + struct.pack("<HBBI", 8, 0, 0x03, 0)
    csz = 28
    th = 20 + csz
    tc = struct.pack("<HHI", 0x0201, th, th + 4 + len(entry)) + struct.pack("<BBHII", 1, 0, 0, 1, th + 4) + struct.pack("<I", csz) + b"\0" * (csz - 4) + struct.pack("<I", 0) + entry
    pkg_h = 288
    pkg = struct.pack("<HHI", 0x0200, pkg_h, pkg_h + len(tc)) + struct.pack("<I", 0x7F) + b"\0" * (pkg_h - 12) + tc
    table = struct.pack("<HHII", 2, 12, 12 + len(vals) + len(pkg), 1) + vals + pkg
    t.check("ARSC resolves a string reference", Arsc(table).lookup(0x7F010000) == "Hello Label")
    t.check("ARSC missing entry returns None", Arsc(table).lookup(0x7F010005) is None)


def pool_bytes(strings):
    data, offs = b"", []
    for s in strings:
        offs.append(len(data))
        data += struct.pack("<H", len(s)) + s.encode("utf-16-le") + b"\0\0"
    while len(data) % 4:
        data += b"\0"
    hs = 28
    return struct.pack("<HHIIIIII", 1, hs, hs + 4 * len(strings) + len(data), len(strings), 0, 0, hs + 4 * len(strings), 0) \
        + b"".join(struct.pack("<I", o) for o in offs) + data


def t_pptx(t, tmp):
    import xml.etree.ElementTree as ET
    p = os.path.join(tmp, "deck.pptx")
    img = io.BytesIO()
    if get_pillow():
        get_pillow()[0].new("RGB", (40, 20), "red").save(img, "JPEG")
        raw = img.getvalue()
    else:
        raw = b"\xff\xd8\xff\xd9"
    build_pptx(p, [(raw, 40, 20), (raw, 20, 40)])
    with zipfile.ZipFile(p) as z:
        bad = []
        for n in z.namelist():
            if n.endswith(".xml") or n.endswith(".rels"):
                try:
                    ET.fromstring(z.read(n))
                except ET.ParseError:
                    bad.append(n)
        t.check("pptx parts are well-formed XML", not bad and "ppt/slides/slide2.xml" in z.namelist(), str(bad))
    try:
        from pptx import Presentation
        t.check("pptx opens in python-pptx with 2 slides", len(Presentation(p).slides) == 2)
    except ImportError:
        print("SKIP  python-pptx is not installed; the package structure was checked above")


def t_patch_engine(t):
    mini = "<head><title>x</title></head><script>\nconst A=1;\n/*S*/fake data;/*E*/\nlet B=mockApi.go();\n</script>"
    ok = [R("t", "<title>x</title>", "<title>y</title>"), C("c", "/*S*/", "/*E*/", ""), X("x", r"mockApi\.", "api.", 1)]
    out, rep = apply_patches(mini, ok)
    t.check("patch engine applies replace/cut/regex", "<title>y</title>" in out and "fake data" not in out and "api.go()" in out and all(r[1] for r in rep))
    for name, bad in (("missing anchor", [R("m", "NOPE", "x")]), ("ambiguous anchor", [R("a", "a", "b")]),
                      ("cut end before start", [C("c", "/*E*/", "/*S*/", "")]), ("regex below minimum", [X("r", r"zzz", "y", 1)])):
        try:
            apply_patches(mini, bad)
            t.check("patch engine fails loudly on " + name, False)
        except PatchError as e:
            t.check("patch engine fails loudly on " + name, bad[0][1] in str(e))


def t_html_scan(t):
    t.check("scan flags mock words", len(check_html("<p>Mock folder</p>")) == 1 and len(check_html("x simulated y")) == 1)
    t.check("scan flags fake-layer identifiers", len(check_html("mockApi.list(); TREE[p]; nap(5)")) >= 3)
    t.check("scan allows migration keys", check_html("localStorage.getItem('fv_mock_pf')") == [])
    t.check("scan passes clean html", check_html("<p>FileVault</p><script>const api={};</script>") == [])
    if APP_HTML_Z:
        html = zlib.decompress(base64.b64decode(APP_HTML_Z)).decode("utf-8")
        probs = check_html(html)
        t.check("embedded web app has no mock/simulated/fake leftovers", not probs, "; ".join(probs[:3]))
        t.check("embedded web app uses the real api client", "const api=(()=>{" in html and "/api/list?path=" in html)
        t.check("embedded web app asks for real app icons", "/api/appicon" in html and "const appKind=" in html and "appic:1" in html)
    else:
        print("SKIP  embedded web app checks (nothing embedded yet)")


def t_direct_ops(t, tmp):
    base = os.path.join(tmp, "ops")
    os.makedirs(base)
    cx = Cx()
    r = api_mkdir(cx, base, "sub")
    t.check("mkdir creates and re-stats", r["path"] == base + "/sub" and os.path.isdir(r["path"]))
    t.raises("mkdir rejects existing", lambda: api_mkdir(cx, base, "sub"), 409, "already exists")
    t.raises("mkdir rejects bad name", lambda: api_mkdir(cx, base, "a/b"))
    api_touch(cx, base, "a.txt")
    t.raises("touch rejects existing", lambda: api_touch(cx, base, "a.txt"), 409)
    api_save(cx, base + "/a.txt", "héllo wörld\r\nline2\r\n", "utf-8")
    rd = api_read(base + "/a.txt")
    t.check("read returns content, enc, crlf", rd["content"].startswith("héllo") and rd["enc"] == "utf-8" and rd["crlf"] is True)
    with open(base + "/latin.txt", "wb") as f:
        f.write("caf\xe9".encode("latin-1"))
    t.check("read falls back to latin-1", api_read(base + "/latin.txt")["enc"] == "latin-1")
    with open(base + "/bin.dat", "wb") as f:
        f.write(b"\x00\x01\x02binary")
    t.raises("read rejects binary", lambda: api_read(base + "/bin.dat"), 415, "Binary")
    with open(base + "/utf16.txt", "wb") as f:
        f.write(b"\xff\xfe" + "hi".encode("utf-16-le"))
    t.check("read understands UTF-16 BOM", api_read(base + "/utf16.txt")["content"] == "hi")
    api_save(cx, base + "/utf16.txt", "bye", "utf-16-le")
    t.check("save keeps UTF-16 BOM", open(base + "/utf16.txt", "rb").read() == b"\xff\xfe" + "bye".encode("utf-16-le"))
    big = base + "/big.txt"
    with open(big, "wb") as f:
        f.write(b"a" * (EDIT_LIMIT + 10))
    t.raises("read rejects files over 2 MB", lambda: api_read(big), 413)
    d = api_duplicate(cx, base + "/a.txt")
    t.check("duplicate names 'X copy.ext'", d["name"] == "a copy.txt" and os.path.isfile(d["path"]))
    d2 = api_duplicate(cx, base + "/a.txt")
    t.check("duplicate makes unique names", d2["name"] == "a copy (1).txt", d2["name"])
    rn = api_rename(cx, base + "/a copy.txt", "b.txt")
    t.check("rename returns the new path", rn["path"] == base + "/b.txt" and os.path.exists(rn["path"]))
    t.raises("rename rejects existing name", lambda: api_rename(cx, base + "/b.txt", "a.txt"), 409)
    res = transfer_many(cx, [base + "/a.txt", base + "/missing.txt"], base + "/sub", False)
    t.check("copy reports done and failed", res["done"] == 1 and len(res["failed"]) == 1 and res["failed"][0]["path"].endswith("missing.txt"))
    res = transfer_many(cx, [base + "/a.txt"], base + "/sub", False)
    t.check("copy uses unique names", os.path.isfile(base + "/sub/a (1).txt"))
    t.raises("copy folder into itself is refused", lambda: transfer_one(cx, base + "/sub", base + "/sub"), None, "into itself")
    os.makedirs(base + "/tree/inner")
    with open(base + "/tree/inner/f.txt", "w") as f:
        f.write("deep")
    transfer_one(cx, base + "/tree", base + "/sub", move=True)
    t.check("move relocates and removes the source", os.path.isfile(base + "/sub/tree/inner/f.txt") and not os.path.exists(base + "/tree"))
    cp = base + "/cp_target"
    copy_tree_direct(base + "/sub/tree", cp)
    verify_same(base + "/sub/tree", cp)
    with open(cp + "/inner/f.txt", "a") as f:
        f.write("x")
    t.raises("verify_same detects a mismatch and removes the copy", lambda: verify_same(base + "/sub/tree", cp), None, "Verification failed")
    t.check("failed verification deleted the bad copy", not os.path.exists(cp))
    ch = api_chmod(cx, base + "/b.txt", "u+rwx,go-rwx", False, "")
    t.check("chmod symbolic verified by stat", ch["item"]["mode"] == 0o700 and "verified" in ch["note"], str(ch))
    os.makedirs(base + "/perm/d")
    open(base + "/perm/d/f", "w").close()
    api_chmod(cx, base + "/perm", "750", True, "")
    t.check("chmod recursive", stat.S_IMODE(os.stat(base + "/perm/d/f").st_mode) == 0o750)
    cb = api_chmod_batch(cx, [base + "/perm"], "640", "750", "", True)
    t.check("chmod_batch applies file and folder modes", cb["done"] == 1 and stat.S_IMODE(os.stat(base + "/perm/d/f").st_mode) == 0o640
            and stat.S_IMODE(os.stat(base + "/perm/d").st_mode) == 0o750)
    t.raises("chmod needs something to change", lambda: api_chmod(cx, base + "/b.txt", "", False, ""))
    t.raises("recursive chmod on protected path refused", lambda: api_chmod(cx, "/system", "777", True, ""), None, "protected")
    t.raises("delete protected path refused", lambda: delete_path(cx, "/system"), None, "protected")
    t.raises("rename protected path refused", lambda: api_rename(cx, "/sdcard", "x"), None, "protected")
    os.symlink(base + "/sub", base + "/link_to_dir")
    items = {i["n"]: i for i in api_list(base)["items"]}
    t.check("list follows symlink to dir once", items["link_to_dir"]["d"] == 1 and items["link_to_dir"]["l"] == base + "/sub")
    weird = ["new\nline.txt", "it's \"quoted\" $x `y`.txt", "pipe|name.txt", "ユニコード.txt"]
    for w in weird:
        api_touch(cx, base, w)
    names = {i["n"] for i in api_list(base)["items"]}
    t.check("list keeps awkward file names exact", set(weird) <= names)
    s = api_search(base, "COPY", threading.Event())
    t.check("search is case-insensitive and recursive", any(i["n"] == "a copy (1).txt" for i in s["items"]) and not s["truncated"], str([i["n"] for i in s["items"]]))
    bt = api_batch_targets(base, "sub", "files", "")
    t.check("batch_targets 'sub' excludes the base folder's own files", all(parent_of(i["path"]) != base for i in bt["items"]) and bt["items"])
    t.raises("batch_targets needs an extension", lambda: api_batch_targets(base, "folder", "ext", ""), None, "extension")
    bt = api_batch_targets(base, "folder", "ext", ".TXT")
    t.check("batch_targets ext filter", bt["items"] and all(i["n"].lower().endswith(".txt") and not i["d"] for i in bt["items"]))
    with open(base + "/c1.txt", "w") as f:
        f.write("one two one\n")
    dry = api_batch_content(cx, [base + "/c1.txt", base + "/bin.dat", base + "/sub"], "replace", "one", "1", "append", True)
    t.check("batch_content dry run counts", dry["files"][0]["count"] == 2 and dry["changed"] == 1 and dry["files"][1].get("skipped") == "Binary file")
    t.check("batch_content dry run changes nothing", open(base + "/c1.txt").read() == "one two one\n")
    api_batch_content(cx, [base + "/c1.txt"], "replace", "one", "1", "append", False)
    t.check("batch_content applies and backs up", open(base + "/c1.txt").read() == "1 two 1\n" and os.path.isdir(os.path.join(os.environ["HOME"], ".antool", "backups")))
    api_batch_content(cx, [base + "/c1.txt"], "add", "tail", "", "append", False)
    t.check("batch_content add appends a line", open(base + "/c1.txt").read() == "1 two 1\ntail\n")
    z = api_zip(cx, [base + "/perm", base + "/b.txt"], base)
    t.check("zip creates Archive.zip", z["name"] == "Archive.zip" and zipfile.is_zipfile(z["path"]))
    z2 = api_zip(cx, [base + "/b.txt"], base)
    t.check("zip names single item after it", z2["name"] == "b.txt.zip")
    up = upload_stream(cx, base, "a.txt", io.BytesIO(b"uploaded"), 8)
    t.check("upload picks a unique name and checks size", up["name"] == "a (1).txt" and open(up["path"], "rb").read() == b"uploaded", up["name"])
    t.raises("upload detects a short body", lambda: upload_stream(cx, base, "short.bin", io.BytesIO(b"abc"), 10), None, "interrupted")
    t.check("no partial upload left behind", not [n for n in os.listdir(base) if n.endswith(".part")])
    chunks = b"".join(file_chunks(up["path"], 2, 4))
    t.check("file_chunks serves a byte range", chunks == b"load")
    api_delete(cx, [base + "/b.txt"])
    t.check("delete removes files", not os.path.exists(base + "/b.txt"))
    res = api_delete(cx, [base + "/perm", base + "/nope"])
    t.check("delete removes folders and reports failures", res["done"] == 1 and len(res["failed"]) == 1 and not os.path.exists(base + "/perm"))
    caps = api_caps()
    t.check("caps report tools and hints", "pillow" in caps and "encoders" in caps and "hints" in caps)
    scan = api_scan(base, "image", 2)
    t.check("scan returns the documented shape", scan["ok"] and "items" in scan and "truncated" in scan)


def t_root_layer(t, tmp):
    """Run the su-based code paths with a fake `su` (plain sh, uid=0 answer) so the shell commands are exercised."""
    fake = os.path.join(tmp, "fake_su")
    with open(fake, "w") as f:
        f.write('#!/bin/sh\n[ "$1" = "-c" ] || exit 2\ncase "$2" in id) echo "uid=0(root) gid=0(root)"; exit 0;; esac\nexec sh -c "$2"\n')
    os.chmod(fake, 0o755)
    global SU_CANDIDATES, pick
    saved = (SU_CANDIDATES, dict(_su), pick)
    SU_CANDIDATES = (fake,)
    _su.update(path=None, ok=False, t=0.0)
    _ns["nsenter"] = False
    pick = lambda path, write=False: "root"
    base = os.path.join(tmp, "rootops")
    os.makedirs(base)
    cx = Cx()
    try:
        t.check("fake su is accepted as root", have_root())
        for n in ("plain.txt", "sp ace.txt", "new\nline.txt", "q'uote.txt", "pipe|x.txt", "ユニ.txt", ".hidden"):
            open(os.path.join(base, n), "w").write("x")
        os.makedirs(base + "/folder")
        os.symlink(base + "/folder", base + "/lnk")
        d_items = {i["n"]: i for i in DirectFS.listdir(base)}
        r_items = {i["n"]: i for i in RootFS.listdir(base)}
        t.check("root listing sees the same names", set(d_items) == set(r_items), str(set(d_items) ^ set(r_items)))
        t.check("root listing: modes, types and sizes agree", all(d_items[n]["mode"] == r_items[n]["mode"] and d_items[n]["d"] == r_items[n]["d"] and d_items[n]["b"] == r_items[n]["b"] for n in d_items))
        t.check("root listing: symlink to folder", r_items["lnk"]["d"] == 1 and r_items["lnk"]["l"] == base + "/folder")
        t.check("root listing of an empty folder", RootFS.listdir(base + "/folder") == [])
        t.raises("root listing of a missing folder", lambda: RootFS.listdir(base + "/nope"), 404)
        r = api_mkdir(cx, base, "made")
        t.check("root mkdir", os.path.isdir(r["path"]))
        r = api_touch(cx, base + "/made", "f.txt")
        t.check("root touch", os.path.isfile(r["path"]))
        api_rename(cx, base + "/made/f.txt", "g h.txt")
        t.check("root rename", os.path.isfile(base + "/made/g h.txt"))
        api_save(cx, base + "/made/g h.txt", "root wrote this", "utf-8")
        t.check("root save is atomic and verified", open(base + "/made/g h.txt").read() == "root wrote this")
        t.check("root read", api_read(base + "/made/g h.txt")["content"] == "root wrote this")
        res = transfer_many(cx, [base + "/made"], base + "/folder", False)
        t.check("root copy (cp -a) with permission verify", res["done"] == 1 and os.path.isfile(base + "/folder/made/g h.txt") and any("verified" in n for n in cx.notes), str(res))
        res = transfer_many(cx, [base + "/made"], base + "/folder", True)
        t.check("root move uses unique names and removes source", os.path.isfile(base + "/folder/made (1)/g h.txt") and not os.path.exists(base + "/made"), str(res))
        e = DirectFS.stat(base + "/plain.txt")
        t.check("root stat_many matches direct stat", RootFS.stat(base + "/plain.txt")["mode"] == e["mode"])
        t.check("root names() for unique naming", "plain.txt" in RootFS.names(base))
        ch = api_chmod(cx, base + "/plain.txt", "600", False, "")
        t.check("root chmod read back", ch["item"]["mode"] == 0o600)
        api_delete(cx, [base + "/folder/made", base + "/new\nline.txt", base + "/q'uote.txt"])
        t.check("root delete ladder handles awkward names", not os.path.exists(base + "/new\nline.txt") and not os.path.exists(base + "/q'uote.txt") and not os.path.exists(base + "/folder/made"))
        t.check("root file_chunks range via dd/tail", b"".join(file_chunks(base + "/folder/made (1)/g h.txt", 5, 5)) == b"wrote")
        t.check("root link_info target", RootFS.link_info([base + "/lnk"])[base + "/lnk"] == (True, base + "/folder"))
        t.check("zip through the root reader", zipfile.is_zipfile(api_zip(cx, [base + "/folder"], base)["path"]))
        up = upload_stream(cx, base, "up.bin", io.BytesIO(b"abcdef"), 6)
        t.check("root upload installs the staged file", open(up["path"], "rb").read() == b"abcdef")
        t.check("mount table is readable", isinstance(read_mountinfo(True), list))
        marker = "sleep %d" % (900000 + os.getpid())  # unique at run time, so no unrelated process can match it
        t0 = time.time()
        t.raises("rsh reports a timeout", lambda: rsh(marker, timeout=1), 504)
        if shutil.which("pgrep"):
            time.sleep(0.2)
            left = subprocess.run(["pgrep", "-f", marker], stdout=subprocess.PIPE).stdout.strip()
            t.check("rsh timeout killed the whole process group", left == b"" and time.time() - t0 < 8, left.decode())
        big = os.path.join(tmp, "many")
        os.makedirs(big)
        for i in range(20000):
            open(os.path.join(big, "f%05d.txt" % i), "w").close()
        t1 = time.time()
        items = RootFS.listdir(big)
        took = time.time() - t1
        t.check("root listing of 20,000 entries answers in one call", len(items) == 20000 and took < 20, "%d items in %.1fs" % (len(items), took))
        t2 = time.time()
        direct = api_list(big)["items"]
        t.check("direct listing of 20,000 entries is fast", len(direct) == 20000 and time.time() - t2 < 10)
    finally:
        SU_CANDIDATES = saved[0]
        _su.clear()
        _su.update(saved[1])
        pick = saved[2]
        _ns["nsenter"] = True


# --- self-test: app icons (synthetic APKs: binary manifest + resource table + PNG / vector icons) ---

def ic_t_png(rgb, size=8):
    raw = b"".join(b"\x00" + bytes(rgb) * size for _ in range(size))

    def chunk(tag, data):
        return struct.pack(">I", len(data)) + tag + data + struct.pack(">I", zlib.crc32(tag + data) & 0xFFFFFFFF)
    return (b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", size, size, 8, 2, 0, 0, 0))
            + chunk(b"IDAT", zlib.compress(raw)) + chunk(b"IEND", b""))


def ic_t_pool8(strings):
    """UTF-8 string pool, the way aapt2 writes it."""
    def ln(n):
        return bytes([n]) if n < 128 else bytes([0x80 | (n >> 8), n & 255])
    data, offs = b"", []
    for s in strings:
        offs.append(len(data))
        raw = s.encode("utf-8")
        data += ln(len(s)) + ln(len(raw)) + raw + b"\0"
    data += b"\0" * (-len(data) % 4)
    return (struct.pack("<HHIIIIII", 1, 28, 28 + 4 * len(strings) + len(data), len(strings), 0, 0x100, 28 + 4 * len(strings), 0)
            + b"".join(struct.pack("<I", o) for o in offs) + data)


def ic_t_axml(root, utf8=False):
    """Compile (tag, [(name, resid, kind, value)], [children]) to binary XML. kind: s (string), ref, color, int."""
    named, ids = [], {}

    def walk(e):
        for a in e[1]:
            if a[1]:
                ids[a[0]] = a[1]
                if a[0] not in named:
                    named.append(a[0])
        for k in e[2]:
            walk(k)
    walk(root)
    strings = list(named)

    def si(s):
        if s not in strings:
            strings.append(s)
        return strings.index(s)

    def attr(a):
        name, _, kind, val = a
        if kind == "s":
            return struct.pack("<IIIHBBI", 0xFFFFFFFF, si(name), si(val), 8, 0, 3, si(val))
        return struct.pack("<IIIHBBI", 0xFFFFFFFF, si(name), 0xFFFFFFFF, 8, 0, {"ref": 1, "color": 0x1C, "int": 0x10}[kind], val)

    def node(e):
        tag, attrs, kids = e
        ab = b"".join(attr(a) for a in attrs)
        ext = struct.pack("<IIHHHHHH", 0xFFFFFFFF, si(tag), 20, 20, len(attrs), 0, 0, 0)
        out = struct.pack("<HHIII", 0x0102, 16, 16 + len(ext) + len(ab), 1, 0xFFFFFFFF) + ext + ab
        for k in kids:
            out += node(k)
        return out + struct.pack("<HHIII", 0x0103, 16, 24, 1, 0xFFFFFFFF) + struct.pack("<II", 0xFFFFFFFF, si(tag))
    body = node(root)
    resmap = struct.pack("<HHI", 0x0180, 8, 8 + 4 * len(named)) + b"".join(struct.pack("<I", ids[n]) for n in named)
    chunks = (ic_t_pool8(strings) if utf8 else pool_bytes(strings)) + resmap + body
    return struct.pack("<HHI", 3, 8, 8 + len(chunks)) + chunks


def ic_t_cfg(density=0, sdk=0, night=False, lang=b"\0\0"):
    c = bytearray(32)
    struct.pack_into("<I", c, 0, 32)
    c[8:10] = lang
    struct.pack_into("<H", c, 14, density)
    struct.pack_into("<H", c, 24, sdk)
    c[29] = 0x20 if night else 0
    return bytes(c)


def ic_t_arsc(strings, types, mode="plain", utf8=False):
    """types: {type_id: [(config_bytes, {entry_id: (data_type, data)})]} -> resources.arsc with package 0x7f.
    mode: plain | sparse | off16 (16-bit offsets) | compact (8-byte entries); utf8: UTF-8 value pool."""
    body = b""
    for tid, cfgs in types.items():
        for cfg, entries in cfgs:
            count = max(entries) + 1
            ents, offs = b"", {}
            for i in sorted(entries):
                offs[i] = len(ents)
                dt, data = entries[i]
                if mode == "compact":
                    ents += struct.pack("<HHI", 0, (dt << 8) | 8, data)
                else:
                    ents += struct.pack("<HHI", 8, 0, 0) + struct.pack("<HBBI", 8, 0, dt, data)
            flags, n = 0, count
            if mode == "sparse":
                flags, n = 1, len(entries)
                arr = b"".join(struct.pack("<HH", i, offs[i] // 4) for i in sorted(entries))
            elif mode == "off16":
                flags = 2
                arr = b"".join(struct.pack("<H", offs[i] // 4 if i in entries else 0xFFFF) for i in range(count))
                arr += b"\0" * (-len(arr) % 4)
            else:
                arr = b"".join(struct.pack("<I", offs.get(i, 0xFFFFFFFF)) for i in range(count))
            th = 20 + len(cfg)
            start = th + len(arr)
            body += (struct.pack("<HHI", 0x0201, th, start + len(ents)) + struct.pack("<BBHII", tid, flags, 0, n, start)
                     + cfg + arr + ents)
    vals = ic_t_pool8(strings) if utf8 else pool_bytes(strings)
    pkg = struct.pack("<HHI", 0x0200, 288, 288 + len(body)) + struct.pack("<I", 0x7F) + b"\0" * 276 + body
    return struct.pack("<HHII", 2, 12, 12 + len(vals) + len(pkg), 1) + vals + pkg


def ic_t_manifest(pkg, icon_rid=0, launcher=True):
    attrs = [("icon", 0x01010002, "ref", icon_rid)] if icon_rid else []
    act = ("activity", [("name", 0x01010003, "s", ".Main")], [
        ("intent-filter", [], [
            ("action", [("name", 0x01010003, "s", "android.intent.action.MAIN")], []),
            ("category", [("name", 0x01010003, "s", "android.intent.category.LAUNCHER")], [])])])
    return ic_t_axml(("manifest", [("package", 0, "s", pkg)], [("application", attrs, [act] if launcher else [])]))


def ic_t_zip(path, members):
    """members: [(name, data, deflate_bool)] -> zip file."""
    with zipfile.ZipFile(path, "w") as zf:
        for name, data, deflate in members:
            zf.writestr(zipfile.ZipInfo(name, (2020, 1, 1, 0, 0, 0)), data,
                        compress_type=zipfile.ZIP_DEFLATED if deflate else zipfile.ZIP_STORED)
    return path


def ic_t_legacy_apk(path, hi, lo, pkg="com.test.legacy", pad=0):
    names = ["res/mipmap-xxxhdpi-v4/ic_launcher.png", "res/mipmap-xhdpi-v4/ic_launcher.png"]
    arsc = ic_t_arsc(names, {1: [(ic_t_cfg(640), {0: (3, 0)}), (ic_t_cfg(320), {0: (3, 1)})]})
    members = [("AndroidManifest.xml", ic_t_manifest(pkg, 0x7F010000), True), ("resources.arsc", arsc, False),
               (names[0], hi, False), (names[1], lo, False)]
    if pad:  # junk the engine has to skip over (bigger than a few read blocks)
        members.insert(0, ("assets/pad.bin", os.urandom(pad), False))
    return ic_t_zip(path, members)


def ic_t_adaptive_apk(path):
    names = ["res/mipmap-anydpi-v26/ic_launcher.xml", "res/drawable/fg.xml"]
    drawable = ("adaptive-icon", [], [("background", [("drawable", 0x01010199, "ref", 0x7F020000)], []),
                                      ("foreground", [("drawable", 0x01010199, "ref", 0x7F030000)], [])])
    vector = ("vector", [("viewportWidth", 0x01010402, "int", 108), ("viewportHeight", 0x01010403, "int", 108)], [
        ("path", [("fillColor", 0x01010404, "color", 0xFFFF0000), ("pathData", 0x01010405, "s", "M0,0L108,0L108,108Z")], [])])
    arsc = ic_t_arsc(names, {1: [(ic_t_cfg(0xFFFE, sdk=26), {0: (3, 0)})],
                             2: [(ic_t_cfg(), {0: (0x1C, 0xFF00FF00)})],
                             3: [(ic_t_cfg(), {0: (3, 1)})]})
    return ic_t_zip(path, [("AndroidManifest.xml", ic_t_manifest("com.test.adaptive", 0x7F010000), True),
                           ("resources.arsc", arsc, False), (names[0], ic_t_axml(drawable), True), (names[1], ic_t_axml(vector), True)])


class IcFakeHandler:
    def __init__(self, q):
        self.q, self.sent, self.wfile = q, None, io.BytesIO()

    def _hdrs(self, status, ctype, length=None, extra=None, cache="no-store"):
        self.sent = (status, ctype, length, extra or {}, cache)


def t_icons(t, tmp):
    import xml.etree.ElementTree as ET
    global ic_installed, ic_compute, rsh_text, SU_CANDIDATES, pick
    base = os.path.join(tmp, "icons")
    os.makedirs(base)
    hi, lo = ic_t_png((200, 30, 30)), ic_t_png((30, 30, 200))
    t.check("png helper makes a bitmap the sniffer accepts", ic_mime(hi) == "image/png")

    # resource table encodings: plain / sparse / 16-bit offsets / compact entries, UTF-16 and UTF-8 pools
    long_name = "res/drawable/" + "x" * 200 + ".png"
    odd_name = "res/drawable/\u00e9\u00e8-\u4e2d.png"
    strings = ["res/a.png", long_name, odd_name]
    types = {1: [(ic_t_cfg(480), {0: (3, 0), 3: (3, 1), 7: (0x1C, 0xFF112233), 9: (1, 0x7F020001)}),
                 (ic_t_cfg(160, sdk=21, night=True), {3: (3, 2)})]}
    for mode in ("plain", "sparse", "off16", "compact"):
        for utf8 in (False, True):
            tab = IcArsc(ic_t_arsc(strings, types, mode, utf8))
            tag = "%s, %s pool" % (mode, "UTF-8" if utf8 else "UTF-16")
            r0, r3, r7, r9 = (tab.lookup(0x7F010000 + e) for e in (0, 3, 7, 9))
            t.check("arsc %s: plain string entry" % tag, [(c[1], dt, sv) for c, dt, _, sv in r0] == [(480, 3, "res/a.png")], str(r0))
            t.check("arsc %s: one entry in two configurations (long and non-ASCII names)" % tag,
                    [(c, dt, sv) for c, dt, _, sv in r3] == [(("", 480, 0, False), 3, long_name), (("", 160, 21, True), 3, odd_name)], str(r3))
            t.check("arsc %s: colour and reference entries" % tag,
                    [(dt, d) for _, dt, d, _ in r7] == [(0x1C, 0xFF112233)] and [(dt, d) for _, dt, d, _ in r9] == [(1, 0x7F020001)], str((r7, r9)))
            t.check("arsc %s: missing entries and other types are empty" % tag,
                    all(tab.lookup(x) == [] for x in (0x7F010001, 0x7F010008, 0x7F010020, 0x7F020000, 0x01010000)))
    man8 = ic_t_axml(("manifest", [("package", 0, "s", "com.test.utf8")], [("application", [("icon", 0x01010002, "ref", 0x7F010000)], [])]), utf8=True)
    node = ic_axml(man8)
    t.check("binary xml with a UTF-8 pool is read", node is not None and node.a["package"][2] == "com.test.utf8" and node.kids[0].a["icon"][1] == 0x7F010000)

    # plain APK, bitmap icon: the highest density wins
    legacy = ic_t_legacy_apk(base + "/legacy.apk", hi, lo)
    r = ic_compute(legacy)
    t.check("APK bitmap icon is returned as stored (highest density)", r is not None and r[0] == hi and r[1] == "image/png", str(r and r[2]))
    t.check("APK bitmap icon reports where it came from", r is not None and "ic_launcher.png" in r[2])

    # adaptive icon with a colour background and a vector foreground -> SVG
    r = ic_compute(ic_t_adaptive_apk(base + "/adaptive.apk"))
    svg = r[0].decode("utf-8") if r else ""
    t.check("adaptive icon becomes an SVG", r is not None and r[1] == "image/svg+xml" and svg.startswith("<svg"), svg[:80])
    t.check("adaptive icon keeps background colour and vector path", '#00ff00' in svg and 'd="M0,0L108,0L108,108Z"' in svg and 'fill="#ff0000"' in svg and "clip-path" in svg)
    try:
        ET.fromstring(svg)
        t.check("adaptive icon SVG is well-formed XML", True)
    except ET.ParseError as e:
        t.check("adaptive icon SVG is well-formed XML", False, str(e))

    # gradients (shape gradient, and a vector filled with a gradient file); they need the math module
    gn = ["res/mipmap-anydpi-v26/g.xml", "res/drawable/oval.xml", "res/drawable/vec.xml", "res/color/grad.xml"]
    oval = ("shape", [("shape", 0, "int", 1)], [("gradient", [("startColor", 0, "color", 0xFFFF0000), ("endColor", 0, "color", 0xFF0000FF),
                                                             ("angle", 0, "int", 90)], [])])
    vec = ("vector", [("viewportWidth", 0x01010402, "int", 108), ("viewportHeight", 0x01010403, "int", 108)], [
        ("path", [("fillColor", 0x01010404, "ref", 0x7F020001), ("pathData", 0x01010405, "s", "M0,0L108,0L108,108Z")], [])])
    grad = ("gradient", [("startX", 0, "int", 0), ("startY", 0, "int", 0), ("endX", 0, "int", 108), ("endY", 0, "int", 108)], [
        ("item", [("offset", 0, "int", 0), ("color", 0, "color", 0xFFFFFF00)], []), ("item", [("offset", 0, "int", 1), ("color", 0, "color", 0xFF00FFFF)], [])])
    adg = ("adaptive-icon", [], [("background", [("drawable", 0x01010199, "ref", 0x7F030000)], []),
                                 ("foreground", [("drawable", 0x01010199, "ref", 0x7F030001)], [])])
    garsc = ic_t_arsc(gn, {1: [(ic_t_cfg(0xFFFE, sdk=26), {0: (3, 0)})], 2: [(ic_t_cfg(), {1: (3, 3)})],
                           3: [(ic_t_cfg(), {0: (3, 1), 1: (3, 2)})]})
    gapk = ic_t_zip(base + "/grad.apk", [("AndroidManifest.xml", ic_t_manifest("com.test.grad", 0x7F010000), True), ("resources.arsc", garsc, False),
                                         (gn[0], ic_t_axml(adg), True), (gn[1], ic_t_axml(oval), True), (gn[2], ic_t_axml(vec), True),
                                         (gn[3], ic_t_axml(grad), True)])
    r = ic_compute(gapk)
    svg = r[0].decode("utf-8") if r else ""
    t.check("shape gradient is drawn (oval, linear gradient, both colours)", '<ellipse' in svg and '<linearGradient id="g1" x1="0.5" y1="1" x2="0.5" y2="0">' in svg
            and 'stop-color="#ff0000"' in svg and 'stop-color="#0000ff"' in svg, svg[:300])
    t.check("vector filled with a gradient file is drawn (user-space gradient)", 'gradientUnits="userSpaceOnUse"' in svg and 'fill="url(#g' in svg
            and 'stop-color="#ffff00"' in svg and 'stop-color="#00ffff"' in svg, svg[-400:])
    try:
        ET.fromstring(svg)
        t.check("gradient icon SVG is well-formed XML", True)
    except ET.ParseError as e:
        t.check("gradient icon SVG is well-formed XML", False, str(e))

    # a hostile APK: a wide drawable that refers to itself (300^3 visits) must not keep the builder busy
    hn = ["res/mipmap-anydpi-v26/ic.xml", "res/drawable/loop.xml"]
    loop = ("layer-list", [], [("item", [("drawable", 0x01010199, "ref", 0x7F030000)], []) for _ in range(300)])
    had = ("adaptive-icon", [], [("background", [("drawable", 0x01010199, "ref", 0x7F030000)], []),
                                 ("foreground", [("drawable", 0x01010199, "ref", 0x7F030000)], [])])
    harsc = ic_t_arsc(hn, {1: [(ic_t_cfg(0xFFFE, sdk=26), {0: (3, 0)})], 3: [(ic_t_cfg(), {0: (3, 1)})]})
    hostile = ic_t_zip(base + "/hostile.apk", [("AndroidManifest.xml", ic_t_manifest("com.test.loop", 0x7F010000), True), ("resources.arsc", harsc, False),
                                               (hn[0], ic_t_axml(had), True), (hn[1], ic_t_axml(loop), True)])
    t0 = time.time()
    r = ic_compute(hostile)
    t.check("a self-referencing drawable ends quickly instead of looping", time.time() - t0 < 5 and (r is None or r[1] == "image/svg+xml"), "%.1fs" % (time.time() - t0))

    # installed-style app folder: the bitmap lives in a density split next to base.apk
    inst = base + "/data/app/~~rnd==/com.test.split-abc=="
    os.makedirs(inst)
    sname = "res/mipmap-xxhdpi-v4/ic.png"
    arsc = ic_t_arsc([sname], {1: [(ic_t_cfg(480), {0: (3, 0)})]})
    ic_t_zip(inst + "/base.apk", [("AndroidManifest.xml", ic_t_manifest("com.test.split", 0x7F010000), True), ("resources.arsc", arsc, False)])
    ic_t_zip(inst + "/split_config.xxhdpi.apk", [(sname, hi, False)])
    ic_t_zip(inst + "/split_config.arm64_v8a.apk", [("lib/arm64-v8a/x.so", b"x", False)])
    r = ic_compute(inst + "/base.apk")
    t.check("icon is found in a density split next to base.apk", r is not None and r[0] == hi, str(r and r[2]))
    t.check("a loose APK does not borrow splits from its neighbours", ic_splits(base + "/legacy.apk") == [] and ic_splits(inst + "/base.apk") == [inst + "/split_config.xxhdpi.apk"])
    tgt = ic_dir_target(inst)
    t.check("an app folder stands for the base.apk inside", tgt[0] == inst + "/base.apk" and tgt[2] == os.path.getsize(inst + "/base.apk"), str(tgt))
    r = app_icon(inst, True)
    t.check("app_icon of an app folder returns the icon", r is not None and r[0] == hi)
    sysd = base + "/system/app/Foo"
    os.makedirs(sysd)
    ic_t_legacy_apk(sysd + "/Foo.apk", lo, lo)
    t.check("a system app folder finds Foo.apk", ic_dir_target(sysd)[0] == sysd + "/Foo.apk" and app_icon(sysd, True)[0] == lo)
    t.check("a folder without APK shows no icon", ic_dir_target(base + "/data")[0] is None)

    # package-named data folder -> the installed app (installed list stubbed)
    saved_installed = ic_installed
    ic_installed = lambda max_age=None: {"com.test.legacy": legacy}
    try:
        t.check("package-named data folder resolves to the installed app", app_icon("/sdcard/Android/data/com.test.legacy", True)[0] == hi)
        t.check("data folder of an unknown package shows nothing", ic_dir_target("/data/data/com.nobody.here")[0] is None)
        t.check("only the known app data parents hold package folders", all(PKG_DIRS.match(p) for p in (
            "/data/data", "/data/user/0", "/data/user_de/10", "/sdcard/Android/obb", "/storage/emulated/0/Android/media"))
            and not any(PKG_DIRS.match(p) for p in ("/sdcard/Download", "/data/user", "/sdcard/Android/data/com.x", "/system/app")))
    finally:
        ic_installed = saved_installed
    pm = ic_parse_pm("package:/data/app/~~a=b==/com.x.y-q==/base.apk=com.x.y\npackage:/system/app/Foo/Foo.apk=com.foo\njunk\n")
    t.check("pm list output is parsed (paths may contain '=')", pm == {"com.x.y": "/data/app/~~a=b==/com.x.y-q==/base.apk", "com.foo": "/system/app/Foo/Foo.apk"}, str(pm))

    # bundles
    man = json.dumps({"package_name": "com.test.x", "name": "X", "icon": "icon.png"}).encode()
    inner = open(legacy, "rb").read()
    r = ic_compute(ic_t_zip(base + "/with_icon.xapk", [("manifest.json", man, True), ("icon.png", lo, False), ("com.test.x.apk", inner, False)]))
    t.check("xapk: the icon.png it carries is used", r is not None and r[0] == lo and r[2].startswith("container"), str(r and r[2]))
    r = ic_compute(ic_t_zip(base + "/stored.apks", [("splits/base-master.apk", inner, False), ("toc.pb", b"x", True)]))
    t.check("apks: icon from a STORED base APK, read in place", r is not None and r[0] == hi, str(r and r[2]))
    r = ic_compute(ic_t_zip(base + "/deflated.xpk", [("base.apk", inner, True), ("meta.sai_v2.json", b"{}", True)]))
    t.check("xpk: icon from a compressed base APK", r is not None and r[0] == hi, str(r and r[2]))
    spl = ic_t_zip(base + "/inner_split.apk", [(sname, lo, False)])
    thin = ic_t_zip(base + "/thin.apk", [("AndroidManifest.xml", ic_t_manifest("com.test.split", 0x7F010000), True), ("resources.arsc", arsc, False)])
    r = ic_compute(ic_t_zip(base + "/dens.apkm", [("base.apk", open(thin, "rb").read(), False), ("split_config.xxhdpi.apk", open(spl, "rb").read(), False)]))
    t.check("apkm: density split inside the bundle supplies the bitmap", r is not None and r[0] == lo, str(r and r[2]))
    t.check("bundle without any APK or icon shows nothing", ic_compute(ic_t_zip(base + "/empty.xapk", [("readme.txt", b"hi", True)])) is None)

    # fallbacks
    noicon = ic_t_zip(base + "/noicon.apk", [("AndroidManifest.xml", ic_t_manifest("com.test.noicon"), True),
                                              ("res/mipmap-hdpi/ic_launcher.png", hi, False), ("res/drawable/notif_small.png", lo, False)])
    r = ic_compute(noicon)
    t.check("no icon in the manifest: a launcher bitmap is guessed by name", r is not None and r[0] == hi and r[2].startswith("guessed"), str(r and r[2]))
    plain = base + "/notazip.apk"
    open(plain, "wb").write(b"this is not a zip file at all")
    nones = lambda: len([f for f in os.listdir(app_dir("icons")) if f.endswith(".none")])
    n0 = nones()
    t.check("a file that is no zip shows no icon", app_icon(plain) is None)
    t.check("'no icon' is remembered on disk", nones() == n0 + 1)
    calls = []
    real_compute = ic_compute
    ic_compute = lambda p, s=None: (calls.append(p), real_compute(p, s))[1]
    try:
        app_icon(plain)
    finally:
        ic_compute = real_compute
    t.check("a remembered 'no icon' is not computed again", calls == [])
    t.check("a non-app extension is never opened", app_icon(base + "/readme.zip") is None and app_icon(base + "/legacy.apk.txt") is None)

    # protected zip: encryption flag set on the member, the engine still reads it
    prot = ic_t_zip(base + "/prot.zip", [("a.bin", b"payload" * 50, True)])
    raw = bytearray(open(prot, "rb").read())
    cd = raw.index(b"PK\x01\x02")
    raw[cd + 8] |= 1
    open(prot, "wb").write(bytes(raw))
    with zipfile.ZipFile(prot) as zf:
        t.check("protected member: zipfile itself refuses", _raises_any(lambda: zf.read("a.bin")))
        t.check("protected member: ic_zread decodes it anyway", ic_zread(zf, "a.bin") == b"payload" * 50)
    with zipfile.ZipFile(legacy) as zf:
        t.check("ic_zread refuses a member above the size cap", _raises_any(lambda: ic_zread(zf, "res/mipmap-xhdpi-v4/ic_launcher.png", 10)))

    # cache: second call comes from disk, a changed file is rebuilt, "no icon" is remembered
    r1 = app_icon(legacy)
    r2 = app_icon(legacy)
    t.check("icon is cached on disk after the first build", r1[2] != "cache" and r2[2] == "cache" and r2[0] == r1[0], "%s / %s" % (r1[2], r2[2]))
    ic_t_legacy_apk(legacy, lo, hi, pad=123)
    r3 = app_icon(legacy)
    t.check("a changed APK is rebuilt, not served from the old cache", r3[2] != "cache" and r3[0] == lo)
    known = app_icon(legacy, False, 1, 2)  # caller-supplied mtime/size: its own cache entry
    t.check("caller-supplied mtime/size make a separate cache key", known is not None and known[2] != "cache")

    # route
    h = IcFakeHandler({"path": legacy})
    r_appicon(h)
    t.check("route: 200 with the image and a private cache header", h.sent[0] == 200 and h.sent[1] == "image/png" and h.wfile.getvalue() == lo and "private" in h.sent[4], str(h.sent))
    t.check("route: image response is sandboxed and the source header is plain ASCII", "sandbox" in h.sent[3].get("Content-Security-Policy", "") and h.sent[3]["X-Icon-Source"].isascii())
    h = IcFakeHandler({"path": plain})
    r_appicon(h)
    t.check("route: 204 when there is no icon", h.sent[0] == 204 and h.wfile.getvalue() == b"")
    h = IcFakeHandler({"path": inst, "k": "d"})
    r_appicon(h)
    t.check("route: folder kind answers with the app icon, cached briefly", h.sent[0] == 200 and h.wfile.getvalue() == hi and "max-age=300" in h.sent[4], str(h.sent))
    t.raises("route: relative paths are refused", lambda: r_appicon(IcFakeHandler({"path": "x.apk"})), 400)

    # clearing the thumbnail cache clears the icons too
    removed = clear_thumbs()
    t.check("clear_thumbs also removes cached icons", removed >= 3 and os.listdir(app_dir("icons")) == [], str(removed))

    # through root (fake su): blocks are read with dd, results are identical, big members span many blocks
    fake = os.path.join(tmp, "fake_su_icons")
    with open(fake, "w") as f:
        f.write('#!/bin/sh\n[ "$1" = "-c" ] || exit 2\ncase "$2" in id) echo "uid=0(root) gid=0(root)"; exit 0;; esac\nexec sh -c "$2"\n')
    os.chmod(fake, 0o755)
    big = ic_t_legacy_apk(base + "/big.apk", hi, lo, "com.test.big", pad=5 * 1024 * 1024)
    want = ic_compute(base + "/big.apk")
    saved = (SU_CANDIDATES, dict(_su), pick)
    SU_CANDIDATES = (fake,)
    _su.update(path=None, ok=False, t=0.0)
    _ns["nsenter"] = False
    pick = lambda path, write=False: "root"
    try:
        z = ic_open(base + "/big.apk")
        t.check("unreadable APK is opened through root block reads", isinstance(z.fp, IcRemote))
        ic_close(z)
        got = ic_compute(base + "/big.apk")
        t.check("root block reader gives the same icon as the direct read", got is not None and want is not None and got[0] == want[0] and got[1] == want[1])
        got = ic_compute(base + "/with_icon.xapk")
        t.check("root block reader opens bundles too", got is not None and got[0] == lo)
        got = ic_compute(base + "/stored.apks")
        t.check("root block reader: STORED inner APK is read in place", got is not None and got[0] == hi)
        rem = IcRemote(base + "/big.apk")
        data = open(base + "/big.apk", "rb").read()
        rem.seek(100)
        a = rem.read(5 * ICON_BLOCK)
        rem.seek(-50, 2)
        b = rem.read(1000)
        rem.seek(ICON_BLOCK - 3)
        c = rem.read(10)
        t.check("IcRemote reads across block borders and from the end like a file", a == data[100:100 + 5 * ICON_BLOCK] and b == data[-50:] and c == data[ICON_BLOCK - 3:ICON_BLOCK + 7])
        rem.seek(0)
        t.check("IcRemote big read (many blocks, one fetch) is exact", rem.read() == data)
        t.check("IcRemote refuses a path that does not exist", _raises_any(lambda: IcRemote(base + "/missing.apk")))

        # installed apps through the fake su and a fake `pm`
        binp, pmlog = os.path.join(tmp, "fakebin"), os.path.join(tmp, "pm.log")
        os.makedirs(binp)
        with open(os.path.join(binp, "pm"), "w") as f:
            f.write('#!/bin/sh\necho "$@" >> %s\ncase "$1 $2" in "list packages") echo "package:%s=com.fake.one"; echo "package:/system/app/Foo/Foo.apk=com.fake.two";; esac\n' % (pmlog, legacy))
        os.chmod(os.path.join(binp, "pm"), 0o755)
        saved_path, real_text, shell_calls = os.environ["PATH"], rsh_text, []
        os.environ["PATH"] = binp + ":" + saved_path
        rsh_text = lambda cmd, **kw: (shell_calls.append(cmd), real_text(cmd, **kw))[1]
        _ic_pm.update(t=0.0, map={})
        _ic_miss.clear()
        try:
            t.check("pm list is read through root and parsed", ic_installed() == {"com.fake.one": legacy, "com.fake.two": "/system/app/Foo/Foo.apk"}, str(ic_installed()))
            n0 = len(shell_calls)
            t.check("an installed package is answered from the list, no shell call", ic_installed_apk("com.fake.one") == legacy and len(shell_calls) == n0)
            t.check("an unknown package is not found", ic_installed_apk("com.fake.missing") is None)
            n1 = len(shell_calls)
            t.check("a failed lookup is remembered for a while", ic_installed_apk("com.fake.missing") is None and len(shell_calls) == n1)
            t.check("package names that are no package names never reach the shell", ic_installed_apk("x; rm -rf /") is None
                    and ic_installed_apk("../../etc") is None and len(shell_calls) == n1)
            r = app_icon("/sdcard/Android/data/com.fake.one", True)
            t.check("package folder -> installed app -> icon, all through root", r is not None and r[0] == lo, str(r and r[2]))
        finally:
            os.environ["PATH"] = saved_path
            rsh_text = real_text
            _ic_pm.update(t=0.0, map={})
    finally:
        SU_CANDIDATES = saved[0]
        _su.clear()
        _su.update(saved[1])
        pick = saved[2]
        _ns["nsenter"] = True


def _raises_any(fn):
    try:
        fn()
    except Exception:  # noqa
        return True
    return False


def run_selftest():
    t = SelfTest()
    tmp = tempfile.mkdtemp(prefix="antool_selftest_")
    old_home = os.environ.get("HOME")
    os.environ["HOME"] = tmp
    try:
        for fn in (t_paths, t_unique, t_modes, t_stat_parse, t_children, t_range, t_mounts, t_limiter, t_axml, t_arsc, t_patch_engine, t_html_scan):
            fn(t)
        for fn in (t_save_zip, t_pptx, t_afs, t_afs_data, t_direct_ops, t_icons, t_root_layer):
            fn(t, tmp)
    finally:
        if old_home is None:
            os.environ.pop("HOME", None)
        else:
            os.environ["HOME"] = old_home
        shutil.rmtree(tmp, ignore_errors=True)
    print("-" * 60)
    print("%d checks, %d failed" % (t.n, t.fails))
    return 1 if t.fails else 0


# --- embed, dev, CLI and main() ---

BEGIN_MARK = "# <<<APP_HTML_" + "BEGIN>>>"
END_MARK = "# <<<APP_HTML_" + "END>>>"


def read_text(path):
    with open(path, encoding="utf-8") as f:
        return f.read()


def patched_html(path):
    """Patch FILE.html in memory; exits with a loud report when an anchor or a check fails."""
    try:
        html, report = apply_patches(read_text(path))
    except PatchError as e:
        for name, ok, why in e.report:
            print("  %s  %s%s" % ("OK  " if ok else "FAIL", name, (" - " + why) if why else ""))
        raise SystemExit("Patching failed: %s" % e)
    problems = check_html(html)
    if problems:
        print("The patched web app still contains fake-layer leftovers:")
        for p in problems[:20]:
            print("  -", p)
        raise SystemExit(1)
    return html, report


def embed_into_self(html_path):
    before = read_text(html_path)
    html, report = patched_html(html_path)
    raw = zlib.compress(html.encode("utf-8"), 9)
    z = base64.b64encode(raw).decode("ascii")
    block = "%s\nAPP_HTML_Z = (\n%s\n)\n%s" % (BEGIN_MARK, "\n".join('    "%s"' % z[i:i + 100] for i in range(0, len(z), 100)), END_MARK)
    me = os.path.abspath(__file__)
    src = read_text(me)
    a, b = src.index(BEGIN_MARK), src.index(END_MARK) + len(END_MARK)
    tmp = me + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        f.write(src[:a] + block + src[b:])
    os.replace(tmp, me)
    for name, _, _ in report:
        print("  OK    %s" % name)
    print("Patches applied: %d, failed: 0" % len(report))
    print("Web app: %d bytes -> %d bytes patched -> %d bytes compressed (%d bytes base64)" % (
        len(before.encode("utf-8")), len(html.encode("utf-8")), len(raw), len(z)))
    print("Embedded into %s. Run: python %s" % (me, os.path.basename(me)))
    return 0


def load_app_html(dev_path):
    if dev_path:
        return patched_html(dev_path)[0]
    if not APP_HTML_Z:
        raise SystemExit("No web app embedded. Run: python AnTool.py --embed fake_androidfs.html")
    return zlib.decompress(base64.b64decode(APP_HTML_Z)).decode("utf-8")


def clean_old_temp():
    """Temp files from crashed runs (older than a day)."""
    try:
        d = app_dir("tmp")
        for n in os.listdir(d):
            p = os.path.join(d, n)
            if time.time() - os.path.getmtime(p) > 86400:
                shutil.rmtree(p, ignore_errors=True) if os.path.isdir(p) else os.remove(p)
    except OSError:
        pass


def banner(su):
    bar = "=" * 62
    net = "disabled (--local)" if LOCAL_ONLY else ("http://%s:%d" % (LAN_IP, PORT) if LAN_IP else "unavailable (no Wi-Fi/hotspot detected)")
    print(bar)
    print("  Local     http://127.0.0.1:%d" % PORT)
    print("  Network   %s" % net)
    _m = auth_mode()
    print("  Auth Mode %s" % (("PIN (%d digits · auto-unlock keypad)" % len(PIN)) if _m == "pin" else "PSK (password form)"))
    print("  %s %s" % ("PIN      " if _m == "pin" else "Password ", PIN))
    print("  Root      %s" % ("yes (%s)" % su if su else "no"))
    print(bar)
    print("  Press Ctrl+C to terminate the server.")
    print(bar)
    sys.stdout.flush()


def main(argv=None):
    global PIN, PORT, LAN_IP, LOCAL_ONLY, DEBUG, APP_HTML
    ap = argparse.ArgumentParser(prog="AnTool.py", description="FileVault for a rooted Android phone (Termux).")
    ap.add_argument("--port", type=int, help="listen on this port (default: random 10000-65000)")
    ap.add_argument("--local", action="store_true", help="bind 127.0.0.1 only")
    ap.add_argument("--embed", metavar="FILE.html", help="patch FILE.html and embed it into this script")
    ap.add_argument("--dev", metavar="FILE.html", help="serve FILE.html directly (patched in memory)")
    ap.add_argument("--selftest", action="store_true", help="run the built-in tests")
    ap.add_argument("--debug", action="store_true", help="print tracebacks and debug lines in the terminal")
    args = ap.parse_args(argv)
    DEBUG = args.debug
    if args.selftest:
        return run_selftest()
    if args.embed:
        return embed_into_self(args.embed)
    APP_HTML = load_app_html(args.dev)
    LOCAL_ONLY = args.local
    if sys.stdin.isatty() and args.port is None:
        try:
            _p_in = input("Enter port (leave empty for random): ").strip()
            if _p_in:
                args.port = int(_p_in)
        except Exception:
            pass
    if sys.stdin.isatty():
        try:
            _pin_in = input("Enter PIN / password (any length or characters, empty = random): ")
            PIN = _pin_in if _pin_in else "%06d" % (secrets.randbelow(900000) + 100000)
        except Exception:
            PIN = "%06d" % (secrets.randbelow(900000) + 100000)
    else:
        PIN = "%06d" % (secrets.randbelow(900000) + 100000)
    Sessions.clear_all()
    srv, PORT = bind_server(args.port, args.local)
    LAN_IP = None if args.local else local_ip()
    clean_old_temp()
    banner(find_su())

    def _term(*_):
        raise KeyboardInterrupt
    try:
        signal.signal(signal.SIGTERM, _term)
    except (ValueError, OSError):
        pass
    try:
        srv.serve_forever(poll_interval=0.5)
    except KeyboardInterrupt:
        pass
    finally:
        print("\nShutting down...")
        kill_all_children()
        try:
            srv.server_close()
        except Exception:
            pass
    return 0


# ===== 14. APP_HTML STORAGE BLOB (written by --embed) =====
# <<<APP_HTML_BEGIN>>>
APP_HTML_Z = (
    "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"
    "yuf+wh+Rq/l77s//qvOq96qv+vNPp1PNmf/7b7///lVPceZ/2Xl59vJ7xZm/++3Zq+Mz1Zm/d+p0e2eO0DQKZ/7uq95x77xw5j89"
    "Pn1xdqo48z//9hQXTeHM/+JVr9f7Xjrzd56fPn/5reLMf97rd14qzvwSFOHM/92LkxdUI3Pm73x/9uL8tHDmh85uqmNjodW1LL4e"
    "d53jvnPCtEemQoMga7Y9zxF6EXutKRtQB4U+DVaptu6pbZofS+iaa8TozlmJt1I/dk9KdXpuevXeQtGgPQ6hQnGag4ZGTn3Hxf+0"
    "2e/28T9l9nsn+B+OOAhR2BpIXOF4tkvv2+oa11pJV1Jadf2sYonBtrRFxZofDMY+LCx/LUh7ozGsup1wSzTuZoJNxGck+7gMudW6"
    "ZPlEKuOGhT/bJEgnoW+5udXrfGUdS6c1TkWtjqOQYQsV8k59FedQxZmsglwE7lcBAKs4znEnhlIVx+hFp+rLzzuqxMkJfkyoqIjz"
    "MKzQRSbOwyy2gEeTjnWWi7VFbq7rwBAR8nhtpnNfOcdfCcVXt921jWSJ4SgC0YqnU+tB5O5JUccUaLBaSctDQwmWQXWmsba6LOhK"
    "Ei9gzJhTjupPS5J38bHi2EX+LEoGcu7k/rXI37mRH+6hRSt4bbGqTsr6M7NuxTAf/4Y6oa/qtOBbfCw2DFxcg7qCGjsy/2xuyky7"
    "ua+fcrfq9w7AlJQozI9JYwyek6042e2xeyJcCU6YYgJPVE0+py9Dr8aZgVvg0dZodawzRDRqG7AkzXKmdl8r7Ct5uTA/h51TIeTi"
    "rqp3PBZa5Ypy6d6aWl023VutseEd2ENnzTLCygrXux1yGX7kbppLWa7CUmOFmuLt3HgOiVrOluO9HNqV2WHrPY9ns9A3eAb1jrdJ"
    "cwbLRtVbuGZYe1l5eTAgjHob5SQRZRoM3GlOzvU799bumSK9num9Ic6y6q+A43Is5Ah8qHh8dc+zkt2G0VzdpGcrfRIQMzs9G/XM"
    "n7XS+LoqGZ5omvYNZUTxj9MEVQo0q9E+vzZw6xG4knGHg7v9QNm9tXCZYaDOBZFFQ+2ArLUGhRMUlYaknnLEp2c+4mMWkI3e7qzq"
    "ttS/tqpus5SDFC3c0bVjBGCr+3BxSLc01E/aseHkKD8zmnKzAul8VD+XfayZu3bFQnjVraZ7nb5kmlIEHYdOnVWcZxgtpw1/1g+X"
    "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"
    "PZRZV6jG3/TBU0Fz0x36o6tq/5yyb521s9Mdwovv/NPNnR1P/TvzCAWahL/NMy+78inr6ebWU0/9O2uf0oIk6rX57EzfbqY9WDBm"
    "Nqx2h2xGxUkGeyh9ckWfvO9oMvYazZ1244m7lG/TykjZvmv/knO32lTA1Ve5dWsK/1YWeNJutLat+gVDKWt2VUw0LWZXHtXR2F5q"
    "BxhMdVoDaDR3XbftIGaKYyoDhps80ostGmRr19QHNVLSUCb6N8CowEzENibiidxK6s2qAfXF/XzLDfxBlPEb1NGqJX0XlloL8sH0"
    "I5jE08IOVq9sr9HacfPuxlOqxvGqjc1nzz5DEOFaY2f3KT216KnV2qanzTP3MSHD88aTPefT5m5rq9l19KiNNgknmpuunhIsehoP"
    "BBMSrIjJDfrwRF39dLu7PdjZ9T7d7G2GW1suLHzLWQZbYRhue5/2d/vNXtO1NIdoY+uDbTxr9sOh9+lWt9V/GnifPg02g2fhqpZU"
    "xt6z/pPBwPt00Ow9GwxMe92yHloWdV9rkGipqkALqyhAb6ZcFtyo7lKC17tkH+FuZ6luzq7q7akADqogyvVUuTyKWE75yn72B0H3"
    "VF9aoeeHZ47rDX70b9IJ7Mm3m55wvO2dJ94Yiq32083FadIY/Hh2e7vzRKPF4EeHSuXNrroOOKD9KYHBg++w7FMcl8nVM7kkSJg5"
    "+6fUKx2sYrDkdR0X6JDDdvQ++LG+rfysD8pu2FX+64JL9xUFxDH7YKVHdm08UOiN3dLdlbBvIbOdwe7jJkiaMPyYXd/w7tahv5tV"
    "y5ge0xlTFaH4heUtqaKC4YTuYqE286OX/k2GsLlT+pNeJO0myUN2+IWPQwjeze5/sjzr0VDXuZU/etlYGQ4B6SsiIlByISjC/1ve"
    "u263bWzpov/zFJDbEYkIoij5shwqkIZ8SeJeduy2nKy1Wktt8QKKDC9AAFCXUByjH+I8Q/8+z3AepZ/kzG/OqkIVAEpynN57j7Ez"
    "YhEo1L1mzZo1r3i34yLw3qPEitxvSYkcNKEim56OGfhqZcdPZPKH94utcAXPcgF8663umqMixoLB6dxBZvKj/2tiLPD4rXgEPH7/"
    "YLftu7JjVMGTm4ftVVXz4ZJWxAquENQFT3AaHVwFj/1y0ITg+pZi3DeiqhD+2N5TKCjLpG7AuHWez5tqNwRL5hRLBJeAlrwjkVuC"
    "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"
)
# <<<APP_HTML_END>>>


# ==============================================================================
# AnTool Suite Modular Extensions (SQLite, microSD A-D, Offline Icons, Archive)
# ==============================================================================
_MOD_ROOT = os.path.dirname(os.path.abspath(__file__))
_MOD_STATIC = os.path.join(_MOD_ROOT, "static")
_MOD_CACHE = os.path.join(_MOD_ROOT, "cache")
_MOD_ICONS = os.path.join(_MOD_STATIC, "icons")
_MOD_DB_PATH = os.path.join(_MOD_ROOT, "antool.db")
_suite_db = None
_suite_sd = None
_suite_icons = None
_suite_init_lock = threading.Lock()


def _init_suite_modules():
    global _suite_db, _suite_sd, _suite_icons
    if _suite_db is not None:
        return
    with _suite_init_lock:
        if _suite_db is not None:
            return
        if _MOD_ROOT not in sys.path:
            sys.path.insert(0, _MOD_ROOT)
        import db as _db_mod
        import sdcard as _sd_mod
        import icons as _icons_mod
        os.makedirs(_MOD_CACHE, exist_ok=True)
        os.makedirs(_MOD_ICONS, exist_ok=True)
        _db_mod.init_db(_MOD_DB_PATH)
        _suite_db = _db_mod
        _suite_sd = _sd_mod
        _suite_icons = _icons_mod


def _serve_mod_static(handler, name, ctype):
    import gzip as _gz
    import hashlib as _hl
    p = os.path.join(_MOD_STATIC, name)
    if not os.path.isfile(p):
        return False
    st = os.stat(p)
    key = f"{name}.{int(st.st_mtime)}.{st.st_size}"
    etag = '"' + _hl.sha1(key.encode("utf-8")).hexdigest()[:16] + '"'
    if handler.headers.get("If-None-Match") == etag:
        handler._hdrs(304, ctype, 0, {"ETag": etag, "Cache-Control": "no-cache"})
        return True
    ae = handler.headers.get("Accept-Encoding", "")
    gz_path = os.path.join(_MOD_CACHE, key + ".gz")
    if "gzip" in ae and ctype.startswith(("text/", "application/javascript")):
        if os.path.isfile(gz_path):
            with open(gz_path, "rb") as f:
                data = f.read()
        else:
            with open(p, "rb") as f:
                raw = f.read()
            data = _gz.compress(raw, compresslevel=6)
            try:
                os.makedirs(_MOD_CACHE, exist_ok=True)
                with open(gz_path, "wb") as f:
                    f.write(data)
            except OSError:
                pass
        hdrs = {"Content-Encoding": "gzip", "ETag": etag, "Cache-Control": "no-cache"}
        if name == "index.html":
            hdrs["Content-Security-Policy"] = CSP_PAGE
        handler._hdrs(200, ctype, len(data), hdrs)
        handler.wfile.write(data)
        return True
    with open(p, "rb") as f:
        data = f.read()
    hdrs = {"ETag": etag, "Cache-Control": "no-cache"}
    if name == "index.html":
        hdrs["Content-Security-Policy"] = CSP_PAGE
    handler._hdrs(200, ctype, len(data), hdrs)
    handler.wfile.write(data)
    return True


def _build_addon_live_css():
    _init_suite_modules()
    custom = _suite_db.get_custom_icons()
    rules = [
        "#at-live-ok{display:inline-flex}",
        "#at-off-banner{display:none!important}",
        ".at-hub-ov,#at-hub-ov{position:fixed;inset:0;z-index:1200;background:rgba(5,8,14,.62);backdrop-filter:blur(16px);-webkit-backdrop-filter:blur(16px);display:flex;align-items:center;justify-content:center;padding:14px}",
        ".at-hub{width:100%;max-width:560px;max-height:86dvh;display:flex;flex-direction:column;background:var(--surface,#161B22);color:var(--text,#C9D1D9);border:1px solid var(--border,#30363D);border-radius:18px;box-shadow:0 24px 64px rgba(0,0,0,.55);overflow:hidden}",
        ".at-hub.at-full{max-width:100%;max-height:100dvh;height:100dvh;border-radius:0}",
        ".at-full-ov{padding:0!important}",
        ".at-hub-h{display:flex;align-items:center;justify-content:space-between;gap:10px;padding:12px 16px;border-bottom:1px solid var(--border,#30363D);background:var(--surface2,#21262D)}",
        ".at-hub-b{padding:14px;overflow-y:auto;display:flex;flex-direction:column;gap:10px}",
        ".at-sec{display:flex;align-items:center;justify-content:space-between;gap:8px;font-size:.82rem;color:var(--text2,#8B949E);font-weight:600}",
        ".at-chip{padding:6px 11px;border-radius:9px;border:1px solid var(--border,#30363D);background:var(--surface,#161B22);color:var(--text,#C9D1D9);font-size:.78rem;font-weight:600;cursor:pointer}",
        ".at-chip:hover{border-color:var(--accent,#3FB950);color:var(--accent,#3FB950)}",
        ".at-rm{width:30px;height:30px;border-radius:8px;border:none;background:transparent;color:var(--text2,#8B949E);font-size:1.3rem;cursor:pointer}",
        ".at-rm:hover{background:var(--surface,#161B22);color:var(--text,#C9D1D9)}",
        ".at-item{width:100%;display:flex;align-items:center;gap:10px;padding:9px 10px;border-radius:11px;border:1px solid transparent;background:transparent;color:var(--text,#C9D1D9);text-align:left;cursor:pointer}",
        ".at-item:hover{background:var(--surface2,#21262D);border-color:var(--border,#30363D)}",
        ".at-ico{width:22px;height:22px;flex-shrink:0}",
        ".at-meta{display:flex;flex-direction:column;min-width:0;flex:1}.at-meta b{font-size:.88rem;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.at-meta small{font-size:.73rem;color:var(--text2,#8B949E)}",
        ".at-empty{text-align:center;color:var(--text2,#8B949E);font-size:.82rem;padding:12px 6px}",
        ".at-apk-acts{display:flex;flex-direction:column;gap:8px;margin-top:6px}",
        ".at-btn{width:100%;padding:11px 14px;border-radius:12px;border:1px solid var(--border,#30363D);background:var(--surface2,#21262D);color:var(--text,#C9D1D9);font-size:.9rem;font-weight:600;cursor:pointer;text-align:left}",
        ".at-btn.primary{background:var(--accent,#3FB950);color:#061209;border-color:transparent;text-align:center}",
        ".at-btn.danger{color:#F85149;border-color:rgba(248,81,73,.35)}",
        ".at-arch-list{display:flex;flex-direction:column;gap:3px;max-height:58dvh;overflow-y:auto}",
        ".at-arch-ed{width:100%;min-height:46dvh;border-radius:12px;border:1px solid var(--border,#30363D);background:var(--bg,#0D1117);color:var(--text,#C9D1D9);font-family:ui-monospace,monospace;font-size:.82rem;padding:10px;resize:vertical}",
        "#upc.at-drag{cursor:grab;touch-action:none;user-select:none}",
        "#upc.at-min{max-height:42px!important;overflow:hidden!important;padding-bottom:6px!important}",
        ".at-up-ctrl{margin-left:auto;display:inline-flex;gap:4px}",
        ".at-up-btn{width:24px;height:24px;border-radius:6px;border:1px solid var(--border,#30363D);background:var(--surface2,#21262D);color:var(--text,#C9D1D9);cursor:pointer;font-size:.9rem;line-height:1}",
        ".sy-part,.sy-parts,.dv-part{overflow:hidden;text-overflow:ellipsis}",
        "#sy-parts,#sy-parts *{max-width:100%;box-sizing:border-box;overflow-wrap:anywhere}",
    ]
    for k, meta in custom.items():
        rules.append(f'.at-ico[data-k="{k}"]{{content:url("/api/icon/{k}")}}')
    return "\n".join(rules)


def _archive_kind(path):
    pl = path.lower()
    if pl.endswith(".emmc.win"):
        return "win"
    if pl.endswith(".win"):
        return "win"
    if pl.endswith(".rar") or pl.endswith(".part1.rar"):
        return "rar"
    if pl.endswith(".f2fs"):
        return "f2fs"
    if pl.endswith(".ext4"):
        return "ext4"
    if pl.endswith(".7z") or pl.endswith(".7z.001"):
        return "7z"
    if pl.endswith(".001"):
        return "7z"
    if pl.endswith((".zip", ".apk", ".xapk", ".apks", ".apkm", ".xpk")):
        return "zip"
    if pl.endswith((".tar.gz", ".tgz")):
        return "tar.gz"
    if pl.endswith((".tar.bz2", ".tbz2")):
        return "tar.bz2"
    if pl.endswith((".tar.xz", ".txz")):
        return "tar.xz"
    if pl.endswith((".tar.lz4", ".tlz4")):
        return "tar.lz4"
    if pl.endswith((".tar.zstd", ".tar.zst", ".tzst")):
        return "tar.zstd"
    if pl.endswith(".tar"):
        return "tar"
    return ""


def _find_7z():
    import shutil as _sh
    for name in ("7z", "7zz", "7za"):
        exe = _sh.which(name)
        if exe:
            return exe
    return None


def _find_rar(extract_only=True):
    import shutil as _sh
    names = ("unrar", "rar", "7z", "7zz") if extract_only else ("rar",)
    for name in names:
        exe = _sh.which(name)
        if exe:
            return exe
    return None


def _is_tar_file(path):
    import tarfile as _tf
    try:
        return _tf.is_tarfile(path)
    except Exception:
        return False


def _decompress_to_tar(path, kind, out_tar):
    import shutil as _sh
    import subprocess as _sp
    if kind == "tar.zstd":
        try:
            from compression import zstd as _zstd  # Python 3.14+
            with _zstd.open(path, "rb") as fin, open(out_tar, "wb") as fout:
                _sh.copyfileobj(fin, fout)
            return
        except Exception:
            pass
        try:
            import zstandard as _zstd2
            with open(path, "rb") as fin, open(out_tar, "wb") as fout:
                _zstd2.ZstdDecompressor().copy_stream(fin, fout)
            return
        except Exception:
            pass
        exe = _sh.which("zstd")
        if exe:
            r = _sp.run([exe, "-dc", path], stdout=open(out_tar, "wb"), stderr=_sp.PIPE)
            if r.returncode != 0:
                raise ApiError("zstd decompress failed: " + r.stderr.decode("utf-8", "replace"), 500)
            return
        raise ApiError("Install zstd on Termux: pkg install zstd", 501)
    if kind == "tar.lz4":
        try:
            import lz4.frame as _lz4
            with _lz4.open(path, "rb") as fin, open(out_tar, "wb") as fout:
                _sh.copyfileobj(fin, fout)
            return
        except Exception:
            pass
        exe = _sh.which("lz4")
        if exe:
            r = _sp.run([exe, "-dc", path], stdout=open(out_tar, "wb"), stderr=_sp.PIPE)
            if r.returncode != 0:
                raise ApiError("lz4 decompress failed: " + r.stderr.decode("utf-8", "replace"), 500)
            return
        raise ApiError("Install lz4 on Termux: pkg install lz4", 501)


def _compress_from_tar(in_tar, kind, out_path, level=6):
    import shutil as _sh
    import subprocess as _sp
    lvl = max(0, min(9, int(level or 6)))
    if kind == "tar.zstd":
        try:
            from compression import zstd as _zstd  # Python 3.14+
            with open(in_tar, "rb") as fin, _zstd.open(out_path, "wb") as fout:
                _sh.copyfileobj(fin, fout)
            return
        except Exception:
            pass
        try:
            import zstandard as _zstd2
            with open(in_tar, "rb") as fin, open(out_path, "wb") as fout:
                _zstd2.ZstdCompressor(level=min(22, max(1, lvl * 2))).copy_stream(fin, fout)
            return
        except Exception:
            pass
        exe = _sh.which("zstd")
        if exe:
            r = _sp.run([exe, f"-{min(19, max(1, lvl * 2))}", "-q", "-f", "-o", out_path, in_tar], stderr=_sp.PIPE)
            if r.returncode != 0:
                raise ApiError("zstd compress failed: " + r.stderr.decode("utf-8", "replace"), 500)
            return
        raise ApiError("Install zstd on Termux: pkg install zstd", 501)
    if kind == "tar.lz4":
        try:
            import lz4.frame as _lz4
            with open(in_tar, "rb") as fin, _lz4.open(out_path, "wb", compression_level=lvl) as fout:
                _sh.copyfileobj(fin, fout)
            return
        except Exception:
            pass
        exe = _sh.which("lz4")
        if exe:
            flag = f"-{max(1, lvl)}"
            r = _sp.run([exe, flag, "-q", "-f", in_tar, out_path], stderr=_sp.PIPE)
            if r.returncode != 0:
                raise ApiError("lz4 compress failed: " + r.stderr.decode("utf-8", "replace"), 500)
            return
        raise ApiError("Install lz4 on Termux: pkg install lz4", 501)


def _check_pw_error(msg):
    ml = (msg or "").lower()
    if any(k in ml for k in ("wrong password", "bad password", "encrypted", "password required", "can not open encrypted")):
        # Use HTTP 423 (Locked), NOT 401, so app.js never logs out!
        raise ApiError("Password required or incorrect", 423)


def _parse_7z_list(exe, path, password=""):
    import subprocess as _sp
    cmd = [exe, "l", "-slt", "-y"]
    if password:
        cmd.append(f"-p{password}")
    else:
        cmd.append("-p")
    cmd.append(path)
    r = _sp.run(cmd, stdout=_sp.PIPE, stderr=_sp.PIPE)
    if r.returncode != 0:
        err = (r.stderr + r.stdout).decode("utf-8", "replace")
        _check_pw_error(err)
        raise ApiError("7z list failed: " + err.strip()[:300], 500)
    text = r.stdout.decode("utf-8", "replace")
    parts = text.split("----------")
    if len(parts) < 2:
        return []
    entries = []
    cur = {}
    for line in parts[-1].splitlines():
        line = line.strip()
        if not line:
            if cur.get("Path"):
                is_dir = cur.get("Folder") == "+" or str(cur.get("Attributes", "")).startswith("D")
                try:
                    sz = int(cur.get("Size") or 0)
                except ValueError:
                    sz = 0
                entries.append({"name": cur["Path"].replace("\\", "/"), "size": sz, "is_dir": is_dir})
            cur = {}
            continue
        if " = " in line:
            k, v = line.split(" = ", 1)
            cur[k.strip()] = v.strip()
    if cur.get("Path"):
        is_dir = cur.get("Folder") == "+" or str(cur.get("Attributes", "")).startswith("D")
        try:
            sz = int(cur.get("Size") or 0)
        except ValueError:
            sz = 0
        entries.append({"name": cur["Path"].replace("\\", "/"), "size": sz, "is_dir": is_dir})
    return entries


def _parse_unrar_list(exe, path, password=""):
    import subprocess as _sp
    if os.path.basename(exe).startswith("7z"):
        return _parse_7z_list(exe, path, password)
    cmd = [exe, "lb"]
    if password:
        cmd.append(f"-p{password}")
    else:
        cmd.append("-p-")
    cmd.append(path)
    r = _sp.run(cmd, stdout=_sp.PIPE, stderr=_sp.PIPE)
    if r.returncode != 0:
        err = (r.stderr + r.stdout).decode("utf-8", "replace")
        _check_pw_error(err)
        raise ApiError("unrar list failed: " + err.strip()[:300], 500)
    entries = []
    for line in r.stdout.decode("utf-8", "replace").splitlines():
        nm = line.strip().replace("\\", "/")
        if nm:
            entries.append({"name": nm, "size": 0, "is_dir": nm.endswith("/")})
    return entries


def _split_file_volumes(filepath, vol_spec):
    """Split an output archive into <file>.001, <file>.002, ... if vol_spec is provided."""
    s = str(vol_spec or "").strip().lower().replace(" ", "")
    if not s:
        return [filepath]
    mult = 1
    if s.endswith("k") or s.endswith("kb"):
        mult = 1024; s = s.rstrip("kb")
    elif s.endswith("m") or s.endswith("mb"):
        mult = 1024 * 1024; s = s.rstrip("mb")
    elif s.endswith("g") or s.endswith("gb"):
        mult = 1024 * 1024 * 1024; s = s.rstrip("gb")
    try:
        vsize = int(float(s) * mult)
    except ValueError:
        raise ApiError("Invalid volume size (e.g. 50m, 100m, 1g)", 400)
    if vsize < 65536:
        raise ApiError("Volume size must be at least 64 KB", 400)
    total = os.path.getsize(filepath)
    if total <= vsize:
        return [filepath]
    outs = []
    idx = 1
    with open(filepath, "rb") as fin:
        while True:
            chunk_left = vsize
            part = f"{filepath}.{idx:03d}"
            wrote = 0
            with open(part, "wb") as fout:
                while chunk_left > 0:
                    buf = fin.read(min(1024 * 1024, chunk_left))
                    if not buf:
                        break
                    fout.write(buf)
                    wrote += len(buf)
                    chunk_left -= len(buf)
            if wrote == 0:
                os.remove(part)
                break
            outs.append(part)
            idx += 1
    os.remove(filepath)
    return outs


def _r_suite_boot(h):
    _init_suite_modules()
    return {
        "ok": True,
        "last_dir": _suite_db.get_state("last_dir", ""),
        "bookmarks": _suite_db.list_bookmarks(),
        "settings": _suite_db.get_settings(),
        "custom_icons": list(_suite_db.get_custom_icons().keys()),
    }


def _r_suite_state(h):
    _init_suite_modules()
    j = h.body()
    if "last_dir" in j:
        _suite_db.set_state("last_dir", str(j["last_dir"]))
    return {"ok": True}


def _r_suite_bm_get(h):
    _init_suite_modules()
    return {"ok": True, "bookmarks": _suite_db.list_bookmarks()}


def _r_suite_bm_add(h):
    _init_suite_modules()
    j = h.body()
    p = str(j.get("path", "")).strip()
    if not p:
        raise ApiError("Missing path", 400)
    n = str(j.get("name", "")).strip() or os.path.basename(p.rstrip("/")) or p
    _suite_db.add_bookmark(p, n, str(j.get("icon", "bookmark")))
    return {"ok": True, "bookmarks": _suite_db.list_bookmarks()}


def _r_suite_bm_del(h):
    _init_suite_modules()
    j = h.body()
    bid = j.get("id")
    p = str(j.get("path", "")).strip()
    if bid is not None and str(bid).strip() != "":
        _suite_db.remove_bookmark(bid=int(bid))
    elif p:
        _suite_db.remove_bookmark(path=p)
    return {"ok": True, "bookmarks": _suite_db.list_bookmarks()}


def _get_storage_scan(force=False):
    _init_suite_modules()
    if not force:
        try:
            cached = _suite_db.load_sdcard_cache()
            if cached and isinstance(cached, dict):
                ts = float(cached.get("checked_at", 0) or 0)
                if ts > 0 and (time.time() - ts) < 180:
                    return {"ok": True, "cached": True, **cached}
        except Exception:
            pass
    res = _suite_sd.detect_all_storages()
    try:
        _suite_db.save_sdcard_cache(res)
    except Exception:
        pass
    return {"ok": True, "cached": False, **res}


def _r_suite_sd(h):
    return _get_storage_scan(force=(h.q.get("refresh", "0") == "1"))


def _r_suite_sd_scan(h):
    return _get_storage_scan(force=True)


def _r_suite_nav_locations(h):
    _init_suite_modules()
    sd = _get_storage_scan(force=(h.q.get("refresh", "0") == "1"))
    cards = sd.get("microsd") or sd.get("cards") or []
    internal = sd.get("internal") or {"label": "Internal Storage", "path": _suite_sd.internal_storage_root()}
    return {
        "ok": True,
        "internal": internal,
        "microsd": cards,
        "cards": cards,
        "plans": sd.get("plans", []),
        "used_plans": sd.get("used_plans", []),
        "bookmarks": _suite_db.list_bookmarks(),
        "cached": sd.get("cached", False),
    }


def _r_suite_icons_list(h):
    _init_suite_modules()
    return {"ok": True, "icons": _suite_icons.list_icons(_MOD_ICONS, _suite_db.get_custom_icons())}


def _r_suite_icons_set(h):
    _init_suite_modules()
    j = h.body()
    key = str(j.get("key", "")).strip()
    mode = str(j.get("mode", "svg")).strip()
    val = str(j.get("value", ""))
    if not key:
        raise ApiError("Missing icon key", 400)
    _suite_db.set_custom_icon(key, mode, val, str(j.get("mime", "image/svg+xml")))
    return {"ok": True, "key": key}


def _r_suite_icons_reset(h):
    _init_suite_modules()
    j = h.body()
    key = str(j.get("key", "")).strip()
    _suite_db.delete_custom_icon(key)
    return {"ok": True}


def _r_suite_icons_fetch_offline(h):
    _init_suite_modules()
    return {"ok": True, **_suite_icons.ensure_offline_icons(_MOD_ICONS, try_online=True)}


def _r_archive_list(h):
    import zipfile as _zf
    import tarfile as _tf
    import tempfile as _tmp
    p = clean_path(h.q.get("path", ""))
    pw = h.q.get("password", "")
    if not os.path.isfile(p):
        raise ApiError("Archive not found", 404)
    kind = _archive_kind(p)
    entries = []
    if kind == "zip":
        with _zf.ZipFile(p, "r") as z:
            for info in z.infolist():
                entries.append({"name": info.filename, "size": info.file_size, "is_dir": info.is_dir()})
    elif kind == "7z":
        try:
            import py7zr as _p7
            with _p7.SevenZipFile(p, "r", password=pw or None) as z:
                for info in z.list():
                    entries.append({"name": info.filename, "size": info.uncompressed, "is_dir": info.is_directory})
        except ImportError:
            exe = _find_7z()
            if not exe:
                raise ApiError("Install 7z on Termux: pkg install p7zip", 501)
            entries = _parse_7z_list(exe, p, pw)
        except Exception as e:
            _check_pw_error(str(e))
            raise ApiError(str(e), 500)
    elif kind == "rar":
        exe = _find_rar(extract_only=True)
        if not exe:
            raise ApiError("Install unrar or 7z on Termux: pkg install unrar", 501)
        entries = _parse_unrar_list(exe, p, pw)
    elif kind in ("win",) and _is_tar_file(p):
        with _tf.open(p, "r:*") as tf:
            for m in tf.getmembers():
                entries.append({"name": m.name, "size": m.size, "is_dir": m.isdir()})
    elif kind in ("ext4", "f2fs", "win"):
        exe = _find_7z()
        if exe:
            entries = _parse_7z_list(exe, p, pw)
        elif have_root() and kind in ("ext4", "f2fs"):
            with _tmp.TemporaryDirectory() as td:
                rc, _, _ = rsh_text(f"mount -o loop,ro {shlex.quote(p)} {shlex.quote(td)}", timeout=15)
                if rc != 0:
                    raise ApiError("Install p7zip or mount requires root loop support", 501)
                try:
                    for root_d, dirs, files in os.walk(td):
                        rel_d = os.path.relpath(root_d, td)
                        if rel_d == ".":
                            rel_d = ""
                        for dn in dirs:
                            entries.append({"name": os.path.join(rel_d, dn).replace("\\", "/") + "/", "size": 0, "is_dir": True})
                        for fn in files:
                            fp = os.path.join(root_d, fn)
                            try:
                                sz = os.path.getsize(fp)
                            except OSError:
                                sz = 0
                            entries.append({"name": os.path.join(rel_d, fn).replace("\\", "/"), "size": sz, "is_dir": False})
                finally:
                    rsh_text(f"umount {shlex.quote(td)}")
        else:
            raise ApiError("Install 7z on Termux to browse partition images: pkg install p7zip", 501)
    elif kind in ("tar.lz4", "tar.zstd"):
        with _tmp.TemporaryDirectory() as td:
            tpath = os.path.join(td, "arc.tar")
            _decompress_to_tar(p, kind, tpath)
            with _tf.open(tpath, "r:") as tf:
                for m in tf.getmembers():
                    entries.append({"name": m.name, "size": m.size, "is_dir": m.isdir()})
    elif kind.startswith("tar"):
        with _tf.open(p, "r:*") as tf:
            for m in tf.getmembers():
                entries.append({"name": m.name, "size": m.size, "is_dir": m.isdir()})
    else:
        raise ApiError("Unsupported archive format", 400)
    return {"ok": True, "kind": kind, "entries": entries}



def _r_archive_raw(h):
    import mimetypes as _mt
    import zipfile as _zf
    import tarfile as _tf
    import tempfile as _tmp
    import subprocess as _sp
    p = clean_path(h.q.get("path", ""))
    entry = h.q.get("entry", "")
    pw = h.q.get("password", "")
    if not os.path.isfile(p) or not entry:
        raise ApiError("Missing archive or entry", 400)
    kind = _archive_kind(p)
    if kind == "zip":
        try:
            with _zf.ZipFile(p, "r") as z:
                target = entry
                names = z.namelist()
                if target not in names:
                    enorm = entry.replace("\\", "/").lstrip("./").lstrip("/")
                    for nm in names:
                        if nm == enorm or nm.replace("\\", "/").lstrip("./").lstrip("/") == enorm:
                            target = nm
                            break
                raw = z.read(target, pwd=pw.encode("utf-8") if pw else None)
        except KeyError:
            raise ApiError("Entry not found in archive: " + entry, 404)
        except RuntimeError as e:
            _check_pw_error(str(e))
            raise ApiError(str(e), 400)
    elif kind in ("7z", "ext4", "f2fs") or (kind == "win" and not _is_tar_file(p)):
        exe = _find_7z()
        if not exe:
            raise ApiError("Install 7z on Termux: pkg install p7zip", 501)
        r = _sp.run([exe, "x", "-so", f"-p{pw}" if pw else "-p", p, entry], stdout=_sp.PIPE, stderr=_sp.PIPE)
        if r.returncode != 0:
            err = r.stderr.decode("utf-8", "replace")
            _check_pw_error(err)
            raise ApiError("Read failed: " + err.strip()[:250], 500)
        raw = r.stdout
    elif kind == "rar":
        exe = _find_rar(extract_only=True)
        if not exe:
            raise ApiError("Install unrar on Termux: pkg install unrar", 501)
        cmd = [exe, "x", "-so", f"-p{pw}" if pw else "-p", p, entry] if os.path.basename(exe).startswith("7z") else [exe, "p", "-inul", f"-p{pw}" if pw else "-p-", p, entry]
        r = _sp.run(cmd, stdout=_sp.PIPE, stderr=_sp.PIPE)
        if r.returncode != 0:
            err = r.stderr.decode("utf-8", "replace")
            _check_pw_error(err)
            raise ApiError("rar read failed: " + err.strip()[:250], 500)
        raw = r.stdout
    elif kind in ("tar.lz4", "tar.zstd"):
        with _tmp.TemporaryDirectory() as td:
            tpath = os.path.join(td, "arc.tar")
            _decompress_to_tar(p, kind, tpath)
            with _tf.open(tpath, "r:") as tf:
                f = tf.extractfile(entry)
                if f is None:
                    raise ApiError("Entry is a directory", 400)
                raw = f.read()
    elif kind.startswith("tar") or (kind == "win" and _is_tar_file(p)):
        with _tf.open(p, "r:*") as tf:
            f = tf.extractfile(entry)
            if f is None:
                raise ApiError("Entry is a directory", 400)
            raw = f.read()
    else:
        raise ApiError("Unsupported archive format", 400)
    _MIME_FB = {
        ".png": "image/png", ".jpg": "image/jpeg", ".jpeg": "image/jpeg",
        ".gif": "image/gif", ".webp": "image/webp", ".bmp": "image/bmp",
        ".svg": "image/svg+xml", ".ico": "image/x-icon", ".heic": "image/heic",
        ".avif": "image/avif", ".mp4": "video/mp4", ".mkv": "video/x-matroska",
        ".webm": "video/webm", ".mov": "video/quicktime", ".m4v": "video/x-m4v",
        ".mp3": "audio/mpeg", ".wav": "audio/wav", ".ogg": "audio/ogg",
        ".m4a": "audio/mp4", ".flac": "audio/flac", ".opus": "audio/opus",
        ".pdf": "application/pdf",
    }
    ext_l = os.path.splitext(entry)[1].lower()
    ctype = _MIME_FB.get(ext_l) or _mt.guess_type(entry)[0] or "application/octet-stream"
    total = len(raw)
    rng = h.headers.get("Range")
    if rng and rng.startswith("bytes="):
        try:
            spec = rng[6:].split(",")[0].strip()
            s_part, e_part = spec.split("-", 1)
            start = int(s_part) if s_part else 0
            end = int(e_part) if e_part else total - 1
            start = max(0, min(start, total - 1))
            end = max(start, min(end, total - 1))
            chunk = raw[start:end + 1]
            h._hdrs(206, ctype, len(chunk), {
                "Accept-Ranges": "bytes",
                "Content-Range": f"bytes {start}-{end}/{total}",
                "Cache-Control": "private, max-age=300",
            })
            h.wfile.write(chunk)
            return None
        except Exception:
            pass
    h._hdrs(200, ctype, total, {"Accept-Ranges": "bytes", "Cache-Control": "private, max-age=300"})
    h.wfile.write(raw)
    return None


def _r_archive_read(h):
    import zipfile as _zf
    import tarfile as _tf
    import tempfile as _tmp
    import subprocess as _sp
    p = clean_path(h.q.get("path", ""))
    entry = h.q.get("entry", "")
    pw = h.q.get("password", "")
    if not os.path.isfile(p) or not entry:
        raise ApiError("Missing archive or entry", 400)
    kind = _archive_kind(p)
    if kind == "zip":
        try:
            with _zf.ZipFile(p, "r") as z:
                raw = z.read(entry, pwd=pw.encode("utf-8") if pw else None)
        except RuntimeError as e:
            _check_pw_error(str(e))
            raise ApiError(str(e), 400)
    elif kind in ("7z", "ext4", "f2fs") or (kind == "win" and not _is_tar_file(p)):
        exe = _find_7z()
        if not exe:
            raise ApiError("Install 7z on Termux: pkg install p7zip", 501)
        cmd = [exe, "x", "-so", f"-p{pw}" if pw else "-p", p, entry]
        r = _sp.run(cmd, stdout=_sp.PIPE, stderr=_sp.PIPE)
        if r.returncode != 0:
            err = r.stderr.decode("utf-8", "replace")
            _check_pw_error(err)
            raise ApiError("Read failed: " + err.strip()[:250], 500)
        raw = r.stdout
    elif kind == "rar":
        exe = _find_rar(extract_only=True)
        if not exe:
            raise ApiError("Install unrar on Termux: pkg install unrar", 501)
        if os.path.basename(exe).startswith("7z"):
            cmd = [exe, "x", "-so", f"-p{pw}" if pw else "-p", p, entry]
        else:
            cmd = [exe, "p", "-inul", f"-p{pw}" if pw else "-p-", p, entry]
        r = _sp.run(cmd, stdout=_sp.PIPE, stderr=_sp.PIPE)
        if r.returncode != 0:
            err = r.stderr.decode("utf-8", "replace")
            _check_pw_error(err)
            raise ApiError("rar read failed: " + err.strip()[:250], 500)
        raw = r.stdout
    elif kind in ("tar.lz4", "tar.zstd"):
        with _tmp.TemporaryDirectory() as td:
            tpath = os.path.join(td, "arc.tar")
            _decompress_to_tar(p, kind, tpath)
            with _tf.open(tpath, "r:") as tf:
                f = tf.extractfile(entry)
                if f is None:
                    raise ApiError("Entry is a directory", 400)
                raw = f.read()
    elif kind.startswith("tar") or (kind == "win" and _is_tar_file(p)):
        with _tf.open(p, "r:*") as tf:
            f = tf.extractfile(entry)
            if f is None:
                raise ApiError("Entry is a directory", 400)
            raw = f.read()
    else:
        raise ApiError("Unsupported archive format", 400)
    if len(raw) > 2 * 1024 * 1024:
        raise ApiError("File too large to edit (>2 MB)", 413)
    return {"ok": True, "entry": entry, "content": raw.decode("utf-8", "replace")}


def _r_archive_save(h):
    import zipfile as _zf
    import tarfile as _tf
    import tempfile as _tmp
    import subprocess as _sp
    import io as _io
    j = h.body()
    p = clean_path(j.get("path", ""))
    entry = str(j.get("entry", ""))
    content = str(j.get("content", "")).encode("utf-8")
    pw = str(j.get("password", ""))
    if not os.path.isfile(p) or not entry:
        raise ApiError("Missing archive or entry", 400)
    kind = _archive_kind(p)
    tmp = p + ".at_tmp"
    try:
        if kind == "zip":
            with _zf.ZipFile(p, "r") as zin, _zf.ZipFile(tmp, "w", _zf.ZIP_DEFLATED) as zout:
                replaced = False
                for item in zin.infolist():
                    data = content if item.filename == entry else zin.read(item.filename, pwd=pw.encode("utf-8") if pw else None)
                    if item.filename == entry:
                        replaced = True
                    zout.writestr(item, data)
                if not replaced:
                    zout.writestr(entry, content)
            os.replace(tmp, p)
        elif kind == "7z":
            exe = _find_7z()
            if not exe:
                raise ApiError("Install 7z on Termux to save inside .7z: pkg install p7zip", 501)
            safe_rel = entry.lstrip("/").replace("..", "")
            with _tmp.TemporaryDirectory() as td:
                fp = os.path.join(td, safe_rel)
                os.makedirs(os.path.dirname(fp) or td, exist_ok=True)
                with open(fp, "wb") as f:
                    f.write(content)
                cmd = [exe, "u", "-y"]
                if pw:
                    cmd.append(f"-p{pw}")
                cmd.extend([p, safe_rel])
                r = _sp.run(cmd, cwd=td, stdout=_sp.PIPE, stderr=_sp.PIPE)
                if r.returncode != 0:
                    err = r.stderr.decode("utf-8", "replace")
                    _check_pw_error(err)
                    raise ApiError("7z save failed: " + err.strip()[:250], 500)
        elif kind in ("tar.lz4", "tar.zstd"):
            with _tmp.TemporaryDirectory() as td:
                tin_path = os.path.join(td, "in.tar")
                tout_path = os.path.join(td, "out.tar")
                _decompress_to_tar(p, kind, tin_path)
                with _tf.open(tin_path, "r:") as tin, _tf.open(tout_path, "w") as tout:
                    replaced = False
                    for m in tin.getmembers():
                        if m.name == entry:
                            ti = _tf.TarInfo(name=m.name)
                            ti.size = len(content); ti.mtime = time.time(); ti.mode = m.mode
                            tout.addfile(ti, _io.BytesIO(content))
                            replaced = True
                        else:
                            f = tin.extractfile(m) if m.isfile() else None
                            tout.addfile(m, f)
                    if not replaced:
                        ti = _tf.TarInfo(name=entry); ti.size = len(content); ti.mtime = time.time()
                        tout.addfile(ti, _io.BytesIO(content))
                _compress_from_tar(tout_path, kind, tmp)
                os.replace(tmp, p)
        elif kind.startswith("tar") or (kind == "win" and _is_tar_file(p)):
            wmode = {"tar": "w", "tar.gz": "w:gz", "tar.bz2": "w:bz2", "tar.xz": "w:xz", "win": "w"}.get(kind)
            with _tf.open(p, "r:*") as tin, _tf.open(tmp, wmode) as tout:
                replaced = False
                for m in tin.getmembers():
                    if m.name == entry:
                        ti = _tf.TarInfo(name=m.name)
                        ti.size = len(content); ti.mtime = time.time(); ti.mode = m.mode
                        tout.addfile(ti, _io.BytesIO(content))
                        replaced = True
                    else:
                        f = tin.extractfile(m) if m.isfile() else None
                        tout.addfile(m, f)
                if not replaced:
                    ti = _tf.TarInfo(name=entry); ti.size = len(content); ti.mtime = time.time()
                    tout.addfile(ti, _io.BytesIO(content))
            os.replace(tmp, p)
        else:
            raise ApiError("Editing this archive format is read-only", 400)
    finally:
        if os.path.exists(tmp):
            try:
                os.remove(tmp)
            except OSError:
                pass
    return {"ok": True, "entry": entry}


def _r_archive_extract(h):
    import zipfile as _zf
    import tarfile as _tf
    import tempfile as _tmp
    import subprocess as _sp
    j = h.body()
    p = clean_path(j.get("path", ""))
    pw = str(j.get("password", ""))
    if not os.path.isfile(p):
        raise ApiError("Archive not found", 404)
    stem = os.path.basename(p)
    for ext in (".emmc.win", ".tar.zstd", ".tar.lz4", ".tar.gz", ".tar.bz2", ".tar.xz", ".tar.zst", ".part1.rar", ".7z.001", ".tgz", ".tbz2", ".txz", ".tlz4", ".tzst", ".zip", ".apk", ".rar", ".7z", ".win", ".f2fs", ".ext4", ".tar", ".001"):
        if stem.lower().endswith(ext):
            stem = stem[:-len(ext)]
            break
    dest = os.path.join(os.path.dirname(p), stem or "extracted")
    os.makedirs(dest, exist_ok=True)
    kind = _archive_kind(p)
    if kind == "zip":
        try:
            with _zf.ZipFile(p, "r") as z:
                z.extractall(dest, pwd=pw.encode("utf-8") if pw else None)
        except RuntimeError as e:
            _check_pw_error(str(e))
            raise ApiError(str(e), 400)
    elif kind in ("7z", "ext4", "f2fs") or (kind == "win" and not _is_tar_file(p)):
        exe = _find_7z()
        if not exe:
            raise ApiError("Install 7z on Termux: pkg install p7zip", 501)
        cmd = [exe, "x", "-y", f"-o{dest}", f"-p{pw}" if pw else "-p", p]
        r = _sp.run(cmd, stdout=_sp.PIPE, stderr=_sp.PIPE)
        if r.returncode != 0:
            err = r.stderr.decode("utf-8", "replace")
            _check_pw_error(err)
            raise ApiError("Extract failed: " + err.strip()[:250], 500)
    elif kind == "rar":
        exe = _find_rar(extract_only=True)
        if not exe:
            raise ApiError("Install unrar on Termux: pkg install unrar", 501)
        if os.path.basename(exe).startswith("7z"):
            cmd = [exe, "x", "-y", f"-o{dest}", f"-p{pw}" if pw else "-p", p]
        else:
            cmd = [exe, "x", "-o+", f"-p{pw}" if pw else "-p-", p, dest + "/"]
        r = _sp.run(cmd, stdout=_sp.PIPE, stderr=_sp.PIPE)
        if r.returncode != 0:
            err = r.stderr.decode("utf-8", "replace")
            _check_pw_error(err)
            raise ApiError("rar extract failed: " + err.strip()[:250], 500)
    elif kind in ("tar.lz4", "tar.zstd"):
        with _tmp.TemporaryDirectory() as td:
            tpath = os.path.join(td, "arc.tar")
            _decompress_to_tar(p, kind, tpath)
            with _tf.open(tpath, "r:") as tf:
                tf.extractall(dest)
    elif kind.startswith("tar") or (kind == "win" and _is_tar_file(p)):
        with _tf.open(p, "r:*") as tf:
            tf.extractall(dest)
    else:
        raise ApiError("Unsupported archive format", 400)
    return {"ok": True, "dest": dest}


def _r_archive_create(h):
    import zipfile as _zf
    import tarfile as _tf
    import tempfile as _tmp
    import subprocess as _sp
    j = h.body()
    paths = [clean_path(x) for x in (j.get("paths") or []) if x]
    if not paths:
        raise ApiError("No files selected", 400)
    out_dir = clean_path(j.get("dest_dir") or os.path.dirname(paths[0]))
    fmt = str(j.get("format", "zip")).lower().strip()
    name = str(j.get("name", "archive")).strip() or "archive"
    level = max(0, min(9, int(j.get("level", 6))))
    keep_perm = bool(j.get("keep_permissions", True))
    password = str(j.get("password", ""))
    split_size = str(j.get("split_size", "")).strip()

    ext_map = {
        "zip": ".zip", "7z": ".7z", "tar": ".tar", "tar.gz": ".tar.gz",
        "tar.bz2": ".tar.bz2", "tar.xz": ".tar.xz", "tar.lz4": ".tar.lz4",
        "tar.zstd": ".tar.zstd", "rar": ".rar", "win": ".win",
    }
    ext = ext_map.get(fmt)
    if not ext:
        raise ApiError("Unsupported format: " + fmt, 400)
    if not name.lower().endswith(ext):
        name += ext
    os.makedirs(out_dir, exist_ok=True)
    out_path = os.path.join(out_dir, name)
    if os.path.exists(out_path):
        os.remove(out_path)

    def _tar_filter(ti):
        if not keep_perm:
            ti.mode = 0o755 if ti.isdir() else 0o644
            ti.uid = 0; ti.gid = 0; ti.uname = ""; ti.gname = ""
        return ti

    # Prefer 7z when creating 7z, OR password-protected zip, OR native volume split
    if fmt == "7z" or (fmt == "zip" and password):
        exe = _find_7z()
        if not exe:
            raise ApiError("Install 7z on Termux for .7z / encrypted .zip: pkg install p7zip", 501)
        cmd = [exe, "a", "-y", f"-mx={level}"]
        if fmt == "7z":
            cmd.append("-t7z")
            if password:
                cmd.extend([f"-p{password}", "-mhe=on"])
        else:
            cmd.append("-tzip")
            if password:
                cmd.append(f"-p{password}")
        if split_size:
            cmd.append(f"-v{split_size}")
        cmd.append(out_path)
        cmd.extend([os.path.basename(x) for x in paths])
        r = _sp.run(cmd, cwd=os.path.dirname(paths[0]), stdout=_sp.PIPE, stderr=_sp.PIPE)
        if r.returncode != 0:
            raise ApiError("7z create failed: " + (r.stderr + r.stdout).decode("utf-8", "replace").strip()[:300], 500)
        return {"ok": True, "output": out_path}

    if fmt == "rar":
        exe = _find_rar(extract_only=False)
        if not exe:
            raise ApiError("Creating .rar requires rar CLI (unrar is extract-only).", 501)
        cmd = [exe, "a", "-y", f"-m{min(5, max(0, level // 2))}"]
        if password:
            cmd.append(f"-hp{password}")
        if split_size:
            cmd.append(f"-v{split_size}")
        cmd.append(out_path)
        cmd.extend([os.path.basename(x) for x in paths])
        r = _sp.run(cmd, cwd=os.path.dirname(paths[0]), stdout=_sp.PIPE, stderr=_sp.PIPE)
        if r.returncode != 0:
            raise ApiError("rar create failed: " + (r.stderr + r.stdout).decode("utf-8", "replace").strip()[:300], 500)
        return {"ok": True, "output": out_path}

    if fmt == "zip":
        comp = _zf.ZIP_STORED if level == 0 else _zf.ZIP_DEFLATED
        with _zf.ZipFile(out_path, "w", comp, compresslevel=level if level > 0 else None) as z:
            for p in paths:
                base_n = os.path.basename(p.rstrip("/"))
                if os.path.isdir(p):
                    for rd, _, files in os.walk(p):
                        for fn in files:
                            fp = os.path.join(rd, fn)
                            arcn = os.path.relpath(fp, os.path.dirname(p))
                            zi = _zf.ZipInfo.from_file(fp, arcn)
                            if not keep_perm:
                                zi.external_attr = 0o644 << 16
                            with open(fp, "rb") as f:
                                z.writestr(zi, f.read(), compress_type=comp, compresslevel=level if level > 0 else None)
                elif os.path.isfile(p):
                    zi = _zf.ZipInfo.from_file(p, base_n)
                    if not keep_perm:
                        zi.external_attr = 0o644 << 16
                    with open(p, "rb") as f:
                        z.writestr(zi, f.read(), compress_type=comp, compresslevel=level if level > 0 else None)
        parts = _split_file_volumes(out_path, split_size) if split_size else [out_path]
        return {"ok": True, "output": parts[0], "parts": parts}

    # tar family (tar, win, tar.gz, tar.bz2, tar.xz, tar.lz4, tar.zstd)
    if fmt in ("tar.lz4", "tar.zstd"):
        with _tmp.TemporaryDirectory() as td:
            raw_tar = os.path.join(td, "tmp.tar")
            with _tf.open(raw_tar, "w") as tf:
                for p in paths:
                    tf.add(p, arcname=os.path.basename(p.rstrip("/")), filter=_tar_filter)
            _compress_from_tar(raw_tar, fmt, out_path, level=level)
    else:
        wmode = {"tar": "w", "win": "w", "tar.gz": "w:gz", "tar.bz2": "w:bz2", "tar.xz": "w:xz"}[fmt]
        kwargs = {}
        if fmt in ("tar.gz", "tar.bz2") and level >= 1:
            kwargs["compresslevel"] = level
        elif fmt == "tar.xz":
            kwargs["preset"] = level
        with _tf.open(out_path, wmode, **kwargs) as tf:
            for p in paths:
                tf.add(p, arcname=os.path.basename(p.rstrip("/")), filter=_tar_filter)

    parts = _split_file_volumes(out_path, split_size) if split_size else [out_path]
    return {"ok": True, "output": parts[0], "parts": parts}




def _arch_mounts_root():
    d = os.path.join(os.path.expanduser("~"), ".antool", "arch_mounts")
    os.makedirs(d, exist_ok=True)
    return d


def _arch_extract_to_dir(p, dest, pw=""):
    import zipfile as _zf
    import tarfile as _tf
    import tempfile as _tmp
    import subprocess as _sp
    os.makedirs(dest, exist_ok=True)
    kind = _archive_kind(p)
    if kind == "zip":
        try:
            with _zf.ZipFile(p, "r") as z:
                z.extractall(dest, pwd=pw.encode("utf-8") if pw else None)
        except RuntimeError as e:
            _check_pw_error(str(e))
            raise ApiError(str(e), 400)
    elif kind in ("7z", "ext4", "f2fs") or (kind == "win" and not _is_tar_file(p)):
        exe = _find_7z()
        if not exe:
            raise ApiError("Install 7z on Termux: pkg install p7zip", 501)
        cmd = [exe, "x", "-y", f"-o{dest}", f"-p{pw}" if pw else "-p", p]
        r = _sp.run(cmd, stdout=_sp.PIPE, stderr=_sp.PIPE)
        if r.returncode != 0:
            err = r.stderr.decode("utf-8", "replace")
            _check_pw_error(err)
            raise ApiError("Extract failed: " + err.strip()[:250], 500)
    elif kind == "rar":
        exe = _find_rar(extract_only=True)
        if not exe:
            raise ApiError("Install unrar on Termux: pkg install unrar", 501)
        if os.path.basename(exe).startswith("7z"):
            cmd = [exe, "x", "-y", f"-o{dest}", f"-p{pw}" if pw else "-p", p]
        else:
            cmd = [exe, "x", "-o+", f"-p{pw}" if pw else "-p-", p, dest + "/"]
        r = _sp.run(cmd, stdout=_sp.PIPE, stderr=_sp.PIPE)
        if r.returncode != 0:
            err = r.stderr.decode("utf-8", "replace")
            _check_pw_error(err)
            raise ApiError("rar extract failed: " + err.strip()[:250], 500)
    elif kind in ("tar.lz4", "tar.zstd"):
        with _tmp.TemporaryDirectory() as td:
            tpath = os.path.join(td, "arc.tar")
            _decompress_to_tar(p, kind, tpath)
            with _tf.open(tpath, "r:") as tf:
                tf.extractall(dest)
    elif kind.startswith("tar") or (kind == "win" and _is_tar_file(p)):
        with _tf.open(p, "r:*") as tf:
            tf.extractall(dest)
    else:
        raise ApiError("Unsupported archive format", 400)
    return kind


def _r_archive_mount(h):
    import hashlib as _hl
    import shutil as _sh
    j = h.body()
    p = clean_path(j.get("path", ""))
    pw = str(j.get("password", ""))
    force = bool(j.get("force", False))
    if not os.path.isfile(p):
        raise ApiError("Archive not found", 404)
    st = os.stat(p)
    mid = _hl.sha1(os.path.abspath(p).encode("utf-8")).hexdigest()[:12]
    mdir = os.path.join(_arch_mounts_root(), mid)
    files_dir = os.path.join(mdir, "files")
    meta_path = os.path.join(mdir, "meta.json")
    if not force and os.path.isdir(files_dir) and os.path.isfile(meta_path):
        try:
            with open(meta_path, "r", encoding="utf-8") as f:
                meta = json.load(f)
            if (not meta.get("dirty")) and meta.get("size") == st.st_size and abs(float(meta.get("mtime", 0)) - st.st_mtime) < 0.01:
                return {
                    "ok": True, "mount_id": mid, "mount_dir": files_dir,
                    "archive": p, "name": os.path.basename(p), "kind": meta.get("kind", ""),
                    "cached": True, "dirty": False,
                    "writable": str(meta.get("kind", "")) in _ARCH_WRITABLE_KINDS,
                }
        except Exception:
            pass
    if os.path.isdir(files_dir):
        _sh.rmtree(files_dir, ignore_errors=True)
    os.makedirs(files_dir, exist_ok=True)
    kind = _arch_extract_to_dir(p, files_dir, pw=pw)
    meta = {
        "mount_id": mid,
        "archive": p,
        "name": os.path.basename(p),
        "kind": kind,
        "password": pw,
        "mount_dir": files_dir,
        "size": st.st_size,
        "mtime": st.st_mtime,
        "mounted_at": time.time(),
    }
    with open(meta_path, "w", encoding="utf-8") as f:
        json.dump(meta, f, ensure_ascii=False)
    return {
        "ok": True, "mount_id": mid, "mount_dir": files_dir,
        "archive": p, "name": os.path.basename(p), "kind": kind, "cached": False,
    }


def _r_archive_mounts(h):
    root = _arch_mounts_root()
    out = []
    for name in sorted(os.listdir(root)):
        mdir = os.path.join(root, name)
        meta_path = os.path.join(mdir, "meta.json")
        files_dir = os.path.join(mdir, "files")
        if os.path.isfile(meta_path) and os.path.isdir(files_dir):
            try:
                with open(meta_path, "r", encoding="utf-8") as f:
                    meta = json.load(f)
                out.append({
                    "mount_id": meta.get("mount_id", name),
                    "mount_dir": files_dir,
                    "archive": meta.get("archive", ""),
                    "name": meta.get("name", ""),
                    "kind": meta.get("kind", ""),
                    "dirty": bool(meta.get("dirty", False)),
                    "writable": str(meta.get("kind", "")) in _ARCH_WRITABLE_KINDS,
                })
            except Exception:
                pass
    return {"ok": True, "mounts": out}


def _find_mount_meta(mount_id="", mount_dir=""):
    root = _arch_mounts_root()
    if mount_id:
        mdir = os.path.join(root, os.path.basename(mount_id))
        mp = os.path.join(mdir, "meta.json")
        if os.path.isfile(mp):
            with open(mp, "r", encoding="utf-8") as f:
                return mdir, mp, json.load(f)
    if mount_dir:
        md_norm = os.path.abspath(mount_dir)
        for name in os.listdir(root):
            mdir = os.path.join(root, name)
            mp = os.path.join(mdir, "meta.json")
            fd = os.path.abspath(os.path.join(mdir, "files"))
            if os.path.isfile(mp) and (md_norm == fd or md_norm.startswith(fd + os.sep)):
                with open(mp, "r", encoding="utf-8") as f:
                    return mdir, mp, json.load(f)
    return None, None, None


_ARCH_WRITABLE_KINDS = ("zip", "7z", "tar", "tar.gz", "tar.bz2", "tar.xz")


def _sync_mount_files(mdir, mp, meta, pw=""):
    import zipfile as _zf
    import tarfile as _tf
    import subprocess as _sp
    files_dir = os.path.join(mdir, "files")
    arch_path = meta["archive"]
    kind = str(meta.get("kind", "zip"))
    if not pw:
        pw = str(meta.get("password", ""))
    tmp_out = arch_path + ".antool_tmp"
    if os.path.exists(tmp_out):
        os.remove(tmp_out)
    items = sorted(os.listdir(files_dir)) if os.path.isdir(files_dir) else []
    try:
        if kind == "zip" and not pw:
            with _zf.ZipFile(tmp_out, "w", compression=_zf.ZIP_DEFLATED) as z:
                for root_d, dirs, files in os.walk(files_dir):
                    for fn in files:
                        fp = os.path.join(root_d, fn)
                        z.write(fp, os.path.relpath(fp, files_dir))
        elif kind == "7z" or (kind == "zip" and pw):
            exe = _find_7z()
            if not exe:
                raise ApiError("Install 7z on Termux: pkg install p7zip", 501)
            cmd = [exe, "a", "-y", "-t7z" if kind == "7z" else "-tzip"]
            if pw:
                cmd.append(f"-p{pw}")
                if kind == "7z":
                    cmd.append("-mhe=on")
            cmd.append(tmp_out)
            cmd.extend(items if items else ["."])
            r = _sp.run(cmd, cwd=files_dir, stdout=_sp.PIPE, stderr=_sp.PIPE)
            if r.returncode != 0:
                raise ApiError("Sync failed: " + (r.stderr + r.stdout).decode("utf-8", "replace").strip()[:250], 500)
        elif kind in ("tar", "tar.gz", "tar.bz2", "tar.xz"):
            mode_map = {"tar": "w", "tar.gz": "w:gz", "tar.bz2": "w:bz2", "tar.xz": "w:xz"}
            with _tf.open(tmp_out, mode_map[kind]) as tf:
                for it in items:
                    tf.add(os.path.join(files_dir, it), arcname=it)
        else:
            raise ApiError(f"Saving changes back to .{kind} is not supported yet; extract instead.", 400)
        os.replace(tmp_out, arch_path)
    finally:
        if os.path.exists(tmp_out):
            try:
                os.remove(tmp_out)
            except Exception:
                pass
    st = os.stat(arch_path)
    meta["size"] = st.st_size
    meta["mtime"] = st.st_mtime
    meta["dirty"] = False
    meta["synced_at"] = time.time()
    with open(mp, "w", encoding="utf-8") as f:
        json.dump(meta, f, ensure_ascii=False)
    return {"ok": True, "archive": arch_path, "name": os.path.basename(arch_path), "size": st.st_size}


def _attach_archive_sync(res, paths):
    if not paths:
        return res
    try:
        root_norm = os.path.abspath(_arch_mounts_root())
    except Exception:
        return res
    touched = {}
    for p in paths:
        if not p or not isinstance(p, str):
            continue
        p_norm = os.path.abspath(p)
        if not (p_norm == root_norm or p_norm.startswith(root_norm + os.sep)):
            continue
        mdir, mp, meta = _find_mount_meta(mount_dir=p_norm)
        if mdir and meta and meta.get("mount_id") not in touched:
            touched[meta["mount_id"]] = (mdir, mp, meta)
    if not touched:
        return res
    synced = []
    for mid, (mdir, mp, meta) in touched.items():
        try:
            kind = str(meta.get("kind", ""))
            if kind in _ARCH_WRITABLE_KINDS:
                info = _sync_mount_files(mdir, mp, meta)
                synced.append({"mount_id": mid, "archive": info["archive"], "name": info["name"], "size": info["size"], "ok": True})
            else:
                meta["dirty"] = True
                with open(mp, "w", encoding="utf-8") as f:
                    json.dump(meta, f, ensure_ascii=False)
                synced.append({"mount_id": mid, "archive": meta.get("archive", ""), "name": meta.get("name", ""), "ok": False, "error": f"Read-only format: .{kind}"})
        except Exception as e:
            try:
                meta["dirty"] = True
                with open(mp, "w", encoding="utf-8") as f:
                    json.dump(meta, f, ensure_ascii=False)
            except Exception:
                pass
            synced.append({"mount_id": mid, "archive": meta.get("archive", ""), "name": meta.get("name", ""), "ok": False, "error": str(e)})
    if isinstance(res, dict) and synced:
        res["archive_synced"] = synced
    return res


def _r_archive_sync(h):
    j = h.body()
    mdir, mp, meta = _find_mount_meta(str(j.get("mount_id", "")), str(j.get("mount_dir", "")))
    if not meta:
        raise ApiError("Mounted archive not found", 404)
    pw = str(j.get("password", meta.get("password", "")))
    return _sync_mount_files(mdir, mp, meta, pw=pw)


def _r_archive_unmount(h):
    import shutil as _sh
    j = h.body()
    mdir, mp, meta = _find_mount_meta(str(j.get("mount_id", "")), str(j.get("mount_dir", "")))
    if not mdir:
        return {"ok": True, "removed": False}
    _sh.rmtree(mdir, ignore_errors=True)
    return {"ok": True, "removed": True, "archive": meta.get("archive", "") if meta else ""}


def _r_apk_install(h):
    j = h.body()
    p = clean_path(j.get("path", ""))
    if not os.path.isfile(p):
        raise ApiError("APK not found", 404)
    if have_root():
        rc, out, _ = rsh_text(f"pm install -r {shlex.quote(p)}", timeout=120)
        return {"ok": rc == 0, "message": out.strip() or ("Installed" if rc == 0 else "Install failed")}
    raise ApiError("Root required for silent install; use Download instead.", 403)


def _r_dl_redirect(h):
    return r_download(h)


ROUTES["GET"].update({
    "/api/suite/boot": _r_suite_boot,
    "/api/bookmarks": _r_suite_bm_get,
    "/api/sdcard": _r_suite_sd,
    "/api/sdcard/scan": _r_suite_sd_scan,
    "/api/nav/locations": _r_suite_nav_locations,
    "/api/icons": _r_suite_icons_list,
    "/api/archive/list": _r_archive_list,
    "/api/archive/read": _r_archive_read,
    "/api/archive/raw": _r_archive_raw,
    "/api/archive/mounts": _r_archive_mounts,
    "/api/dl": _r_dl_redirect,
})
ROUTES["POST"].update({
    "/api/state": _r_suite_state,
    "/api/bookmarks/add": _r_suite_bm_add,
    "/api/bookmarks/remove": _r_suite_bm_del,
    "/api/icons/set": _r_suite_icons_set,
    "/api/icons/reset": _r_suite_icons_reset,
    "/api/icons/fetch-offline": _r_suite_icons_fetch_offline,
    "/api/archive/save": _r_archive_save,
    "/api/archive/extract": _r_archive_extract,
    "/api/archive/create": _r_archive_create,
    "/api/archive/mount": _r_archive_mount,
    "/api/archive/sync": _r_archive_sync,
    "/api/archive/unmount": _r_archive_unmount,
    "/api/apk/install": _r_apk_install,
})

if __name__ == "__main__":
    try:
        sys.exit(main())
    except KeyboardInterrupt:
        pass
