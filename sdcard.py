"""Multi-plan microSD card detector (Plans A, B, C, D).

Plan A: Inspect /proc/self/mountinfo & /proc/mounts for removable filesystems (direct children only).
Plan B: Scan /storage, /mnt/media_rw, /media, /run/media for non-usual volume names
        (e.g. EEDK-29KW, FOSK-17, JWSK), with su/ls fallbacks when Permission denied occurs.
Plan C: Query Android Storage Manager (`/system/bin/sm list-volumes public`) and `df -k`
        with su fallback when needed.
Plan D: Inspect env hints, /sys/block/*/removable, /proc/partitions, getprop, and legacy symlinks.
"""
import os
import re
import shutil
import subprocess
import time

# Folders normally present inside /storage that are NOT removable microSD cards
USUAL_STORAGE_NAMES = frozenset({
    "emulated", "0", "1", "legacy", "self", "sdcard0", "sdcard", "sdcard1",
    "obb", "data", "android", "media", "enc_emulated", "knox-emulated",
    "container", "asec", "secure", "runtime", "user", "user_de",
})

EXCLUDED_PREFIXES = (
    "/storage/emulated",
    "/storage/self",
    "/storage/enc_emulated",
    "/storage/knox-emulated",
)

SCAN_ROOTS = ("/storage", "/mnt/media_rw", "/media", "/run/media")
REMOVABLE_FS = frozenset({"vfat", "exfat", "sdfat", "ntfs", "fuse", "fuseblk", "ext4", "f2fs", "sdcardfs"})
VOLUME_NAME_RE = re.compile(r"^[A-Za-z0-9]{2,12}(-[A-Za-z0-9]{2,12})*$")


def _run(cmd, timeout=5):
    try:
        r = subprocess.run(cmd, shell=True, capture_output=True, text=True, timeout=timeout)
        return r.returncode, (r.stdout or "").strip(), (r.stderr or "").strip()
    except Exception as e:
        return 1, "", str(e)


def _has_su():
    return bool(shutil.which("su") or os.path.exists("/system/bin/su") or os.path.exists("/sbin/su"))


def _run_maybe_su(cmd, timeout=5):
    rc, out, err = _run(cmd, timeout=timeout)
    if rc == 0 and out:
        return rc, out, err
    if _has_su():
        safe = cmd.replace('"', '\\"')
        rc2, out2, err2 = _run(f'su -c "{safe}"', timeout=timeout)
        if rc2 == 0 and out2:
            return rc2, out2, err2
    return rc, out, err


def _is_direct_child(mp, roots=SCAN_ROOTS):
    """True only if mp is a direct child directory of one of `roots` (rejects /storage/emulated/0/Android/data)."""
    norm = os.path.normpath(mp)
    for pref in EXCLUDED_PREFIXES:
        if norm == pref or norm.startswith(pref + "/"):
            return False
    parent = os.path.dirname(norm)
    base = os.path.basename(norm)
    if not base or base.startswith("."):
        return False
    if parent in roots:
        return True
    # Allow /media/<user>/<vol> or /run/media/<user>/<vol> on Linux desktops too
    if parent.startswith(("/media/", "/run/media/")) and parent.count("/") == 2:
        return True
    return False


def _stat_fs(path):
    size = used = free = 0
    try:
        st = os.statvfs(path)
        size = int(st.f_blocks * st.f_frsize)
        free = int(st.f_bavail * st.f_frsize)
        used = max(0, size - free)
    except Exception:
        pass
    return size, used, free


def _path_score(card):
    """Prefer readable /storage/<UUID> paths over restricted /mnt/media_rw/<UUID> paths."""
    p = card.get("path", "")
    score = 0
    if card.get("readable"):
        score += 10
    if p.startswith("/storage/"):
        score += 5
    elif p.startswith("/mnt/media_rw/"):
        score += 2
    if card.get("size", 0) > 0:
        score += 1
    return score


def _add_card(found, seen_paths, path, label, plan, fs="", detail="", allow_missing=False):
    rp = os.path.normpath(path)
    if rp in seen_paths:
        return
    for pref in EXCLUDED_PREFIXES:
        if rp == pref or rp.startswith(pref + "/"):
            return
    is_dir = os.path.isdir(rp)
    if not is_dir and not allow_missing:
        return
    readable = is_dir and os.access(rp, os.R_OK)
    seen_paths.add(rp)
    size, used, free = _stat_fs(rp) if is_dir else (0, 0, 0)
    base = os.path.basename(rp)
    found.append({
        "path": rp,
        "label": label or f"microSD ({base})",
        "volume_id": base,
        "plan": plan,
        "fs": fs,
        "detail": detail,
        "size": size,
        "used": used,
        "free": free,
        "readable": readable,
    })


def _list_dir_with_fallback(root):
    """List directory entries using Python first, then ls, then su -c ls."""
    try:
        return sorted(os.listdir(root)), ""
    except PermissionError as e:
        err_msg = str(e)
    except Exception as e:
        return [], str(e)
    rc, out, _ = _run_maybe_su(f"ls -1 {root}", timeout=5)
    if rc == 0 and out:
        entries = [ln.strip() for ln in out.splitlines() if ln.strip()]
        return sorted(set(entries)), ""
    return [], err_msg


def _plan_a_mounts(found, seen):
    """Plan A: Read /proc/self/mountinfo and /proc/mounts (direct volume mounts only)."""
    errors = []
    before = len(found)
    for mfile in ("/proc/self/mountinfo", "/proc/mounts"):
        try:
            with open(mfile, "r", encoding="utf-8", errors="replace") as f:
                for line in f:
                    parts = line.split()
                    if mfile.endswith("mountinfo"):
                        if " - " not in line or len(parts) < 8:
                            continue
                        mp = parts[4].replace("\\040", " ")
                        dash = parts.index("-")
                        fs = parts[dash + 1] if dash + 1 < len(parts) else ""
                    else:
                        if len(parts) < 3:
                            continue
                        mp = parts[1].replace("\\040", " ")
                        fs = parts[2]
                    if fs.lower() not in REMOVABLE_FS:
                        continue
                    if not _is_direct_child(mp):
                        continue
                    base = os.path.basename(mp.rstrip("/"))
                    if base.lower() in USUAL_STORAGE_NAMES:
                        continue
                    _add_card(found, seen, mp, f"microSD ({base})", "A", fs=fs, detail=f"mount from {os.path.basename(mfile)}")
        except Exception as e:
            errors.append(f"{mfile}: {e}")
    return {
        "plan": "A",
        "name": "Mount table (/proc/mounts)",
        "ok": len(found) > before,
        "found": len(found) - before,
        "error": "; ".join(errors) if errors and len(found) == before else "",
    }


def _plan_b_storage_scan(found, seen):
    """Plan B: Look for non-usual folders inside /storage (e.g. EEDK-29KW, FOSK-17, JWSK)."""
    errors = []
    before = len(found)
    for root in SCAN_ROOTS:
        if not os.path.isdir(root):
            continue
        entries, err = _list_dir_with_fallback(root)
        if err and not entries:
            errors.append(f"{root}: {err}")
            continue
        for name in entries:
            if name.startswith(".") or name.lower() in USUAL_STORAGE_NAMES:
                continue
            full = os.path.join(root, name)
            if not _is_direct_child(full):
                continue
            if not os.path.isdir(full):
                continue
            if root == "/storage" or VOLUME_NAME_RE.match(name):
                tag = "volume ID match" if VOLUME_NAME_RE.match(name) else "non-usual /storage folder"
                _add_card(found, seen, full, f"microSD ({name})", "B", detail=tag, allow_missing=False)
    return {
        "plan": "B",
        "name": "Non-usual /storage folder scan",
        "ok": len(found) > before,
        "found": len(found) - before,
        "error": "; ".join(errors) if errors and len(found) == before else "",
    }


def _plan_c_android_sm_df(found, seen):
    """Plan C: Query Android `/system/bin/sm list-volumes public` and `df -k`."""
    errors = []
    before = len(found)
    sm_bin = "/system/bin/sm" if os.path.exists("/system/bin/sm") else shutil.which("sm")
    if sm_bin:
        rc, out, err = _run_maybe_su(f"{sm_bin} list-volumes public", timeout=6)
        if rc == 0 and out:
            for line in out.splitlines():
                parts = line.strip().split()
                if len(parts) >= 3 and parts[1].lower() == "mounted":
                    uuid = parts[2]
                    if uuid.lower() in USUAL_STORAGE_NAMES:
                        continue
                    for prefix in ("/storage/", "/mnt/media_rw/"):
                        cand = prefix + uuid
                        if os.path.isdir(cand):
                            _add_card(found, seen, cand, f"microSD ({uuid})", "C", detail="sm list-volumes")
                            break
        elif err and "not found" not in err.lower():
            errors.append(f"sm: {err[:120]}")
    else:
        errors.append("sm binary unavailable")

    rc, out, err = _run("df -k 2>/dev/null", timeout=5)
    if rc == 0 and out:
        for line in out.splitlines()[1:]:
            cols = line.split()
            if len(cols) < 6:
                continue
            mp = cols[-1]
            if not _is_direct_child(mp):
                continue
            base = os.path.basename(mp.rstrip("/"))
            if base.lower() not in USUAL_STORAGE_NAMES:
                _add_card(found, seen, mp, f"microSD ({base})", "C", detail="df scan")
    elif err:
        errors.append(f"df: {err[:120]}")
    return {
        "plan": "C",
        "name": "Storage Manager & df scan",
        "ok": len(found) > before,
        "found": len(found) - before,
        "error": "; ".join(errors) if errors and len(found) == before else "",
    }


def _plan_d_sys_block_and_props(found, seen):
    """Plan D: Inspect env hints, /sys/block/*/removable, /proc/partitions, getprop & legacy symlinks."""
    errors = []
    before = len(found)
    # 1. Environment variables
    for env_key in ("SECONDARY_STORAGE", "EXTERNAL_STORAGE_SD", "SDCARD_DIR"):
        val = os.environ.get(env_key, "")
        for p in val.split(":"):
            p = p.strip()
            if p and os.path.isdir(p) and os.path.basename(p.rstrip("/")).lower() not in USUAL_STORAGE_NAMES:
                _add_card(found, seen, p, f"microSD ({os.path.basename(p)})", "D", detail=f"env {env_key}")

    # 2. /sys/block removable devices (with fallback)
    removable = []
    try:
        if os.path.isdir("/sys/block"):
            devs, err = _list_dir_with_fallback("/sys/block")
            if err and not devs:
                errors.append(f"/sys/block: {err}")
            for dev in devs:
                rem_f = os.path.join("/sys/block", dev, "removable")
                try:
                    if os.path.isfile(rem_f):
                        with open(rem_f, "r", encoding="utf-8", errors="ignore") as f:
                            if f.read().strip() == "1":
                                removable.append(dev)
                except Exception:
                    pass
    except Exception as e:
        errors.append(f"/sys/block: {e}")

    # 3. /proc/partitions hint for mmcblk1 / sd*
    if not removable and os.path.isfile("/proc/partitions"):
        try:
            with open("/proc/partitions", "r", encoding="utf-8", errors="ignore") as f:
                for line in f:
                    cols = line.split()
                    if len(cols) == 4:
                        dev = cols[3]
                        if re.match(r"^(mmcblk[1-9]|sd[a-z][0-9]*)$", dev):
                            removable.append(dev)
        except Exception:
            pass

    # 4. Retry /storage/* if removable block device exists
    if removable and os.path.isdir("/storage"):
        entries, _ = _list_dir_with_fallback("/storage")
        for name in entries:
            if name.startswith(".") or name.lower() in USUAL_STORAGE_NAMES:
                continue
            full = os.path.join("/storage", name)
            if _is_direct_child(full) and os.path.isdir(full):
                _add_card(found, seen, full, f"microSD ({name})", "D", detail=f"removable block: {','.join(removable[:3])}")

    # 5. Legacy Android mount points & symlinks
    for cand in ("/mnt/extSdCard", "/mnt/external_sd", "/sdcard1", "/storage/extSdCard", "/storage/sdcard1"):
        if os.path.isdir(cand):
            _add_card(found, seen, cand, f"microSD ({os.path.basename(cand)})", "D", detail="legacy symlink")

    return {
        "plan": "D",
        "name": "Block device & legacy path probe",
        "ok": len(found) > before,
        "found": len(found) - before,
        "error": "; ".join(errors) if errors and len(found) == before else (
            f"removable blocks seen: {', '.join(removable[:5])}" if removable and len(found) == before else ""
        ),
    }


def _dedupe_cards(raw_cards):
    """Merge duplicate entries for the same volume ID (preferring readable /storage/<UUID>)."""
    best = {}
    for c in raw_cards:
        key = (c.get("volume_id") or os.path.basename(c["path"])).upper()
        if key not in best or _path_score(c) > _path_score(best[key]):
            best[key] = c
    return list(best.values())


def detect_microsd():
    """Run Plans A, B, C, D and return deduplicated microSD cards + full plan diagnostics."""
    raw_found = []
    seen = set()
    plans = [
        _plan_a_mounts(raw_found, seen),
        _plan_b_storage_scan(raw_found, seen),
        _plan_c_android_sm_df(raw_found, seen),
        _plan_d_sys_block_and_props(raw_found, seen),
    ]
    cards = _dedupe_cards(raw_found)
    used_plans = [p["plan"] for p in plans if p["ok"]]
    return {
        "cards": cards,
        "microsd": cards,
        "plans": plans,
        "used_plans": used_plans,
        "checked_at": time.time(),
    }


def internal_storage_root():
    for p in ("/sdcard", "/storage/emulated/0"):
        if os.path.isdir(p) and os.access(p, os.R_OK):
            return p
    return os.path.expanduser("~")


def detect_all_storages():
    """Alias returning internal storage + detected microSD cards + plans."""
    res = detect_microsd()
    res["internal"] = {
        "label": "Internal Storage",
        "path": internal_storage_root(),
    }
    return res
