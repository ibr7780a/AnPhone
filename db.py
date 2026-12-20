"""SQLite persistence layer for AnTool Suite."""
import json
import os
import sqlite3
import threading
import time

_LOCK = threading.Lock()
_DB_PATH = None

DEFAULT_SETTINGS = {
    # General
    "general.startup_mode": "last",          # last | internal | custom
    "general.custom_start_dir": "",
    "general.confirm_delete": True,
    "general.show_hidden": False,
    "general.view_mode": "list",             # list | grid
    "general.sort_by": "name",               # name | size | mtime
    "general.sort_dir": "asc",               # asc | desc
    # Appearance
    "appearance.theme": "dark",              # dark | midnight | light | contrast
    "appearance.accent": "#38bdf8",
    "appearance.density": "comfortable",     # compact | comfortable | spacious
    "appearance.font_size": 14,
    # Storage & microSD
    "storage.upload_overwrite": False,
    "storage.auto_scan_sd": True,
    # Performance & Offline
    "perf.lazy_modules": True,
    "perf.offline_cache": True,
    # Security
    "security.session_hours": 12,
}


def init_db(db_path):
    global _DB_PATH
    _DB_PATH = db_path
    os.makedirs(os.path.dirname(db_path) or ".", exist_ok=True)
    with _LOCK:
        con = _connect()
        try:
            con.executescript("""
                CREATE TABLE IF NOT EXISTS state (
                    key TEXT PRIMARY KEY,
                    value TEXT NOT NULL,
                    updated_at REAL NOT NULL
                );
                CREATE TABLE IF NOT EXISTS settings (
                    key TEXT PRIMARY KEY,
                    value TEXT NOT NULL,
                    updated_at REAL NOT NULL
                );
                CREATE TABLE IF NOT EXISTS bookmarks (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    name TEXT NOT NULL,
                    path TEXT NOT NULL UNIQUE,
                    icon TEXT NOT NULL DEFAULT 'bookmark',
                    created_at REAL NOT NULL
                );
                CREATE TABLE IF NOT EXISTS history (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    path TEXT NOT NULL,
                    name TEXT NOT NULL,
                    is_dir INTEGER NOT NULL DEFAULT 0,
                    action TEXT NOT NULL DEFAULT 'opened',
                    size INTEGER NOT NULL DEFAULT 0,
                    ts REAL NOT NULL
                );
                CREATE INDEX IF NOT EXISTS idx_history_ts ON history(ts DESC);
                CREATE TABLE IF NOT EXISTS activity (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    ts REAL NOT NULL,
                    kind TEXT NOT NULL,
                    msg TEXT NOT NULL,
                    ip TEXT NOT NULL DEFAULT '',
                    ok INTEGER NOT NULL DEFAULT 1
                );
                CREATE TABLE IF NOT EXISTS custom_icons (
                    icon_key TEXT PRIMARY KEY,
                    mode TEXT NOT NULL,
                    value TEXT NOT NULL,
                    mime TEXT NOT NULL DEFAULT 'image/svg+xml',
                    updated_at REAL NOT NULL
                );
                CREATE TABLE IF NOT EXISTS sdcard_cache (
                    id INTEGER PRIMARY KEY CHECK (id = 1),
                    data TEXT NOT NULL,
                    updated_at REAL NOT NULL
                );
                CREATE TABLE IF NOT EXISTS sessions (
                    token TEXT PRIMARY KEY,
                    expires_at REAL NOT NULL,
                    created_at REAL NOT NULL
                );
            """)
            now = time.time()
            for k, v in DEFAULT_SETTINGS.items():
                con.execute(
                    "INSERT OR IGNORE INTO settings(key, value, updated_at) VALUES(?,?,?)",
                    (k, json.dumps(v), now),
                )
            con.commit()
        finally:
            con.close()


def _connect():
    con = sqlite3.connect(_DB_PATH, timeout=15)
    con.row_factory = sqlite3.Row
    return con


def get_state(key, default=None):
    with _LOCK:
        con = _connect()
        try:
            row = con.execute("SELECT value FROM state WHERE key=?", (key,)).fetchone()
            return json.loads(row["value"]) if row else default
        finally:
            con.close()


def set_state(key, value):
    with _LOCK:
        con = _connect()
        try:
            con.execute(
                "INSERT INTO state(key, value, updated_at) VALUES(?,?,?) "
                "ON CONFLICT(key) DO UPDATE SET value=excluded.value, updated_at=excluded.updated_at",
                (key, json.dumps(value), time.time()),
            )
            con.commit()
        finally:
            con.close()


def get_settings():
    out = dict(DEFAULT_SETTINGS)
    with _LOCK:
        con = _connect()
        try:
            for row in con.execute("SELECT key, value FROM settings"):
                try:
                    out[row["key"]] = json.loads(row["value"])
                except Exception:
                    out[row["key"]] = row["value"]
        finally:
            con.close()
    return out


def update_settings(updates):
    now = time.time()
    with _LOCK:
        con = _connect()
        try:
            for k, v in updates.items():
                con.execute(
                    "INSERT INTO settings(key, value, updated_at) VALUES(?,?,?) "
                    "ON CONFLICT(key) DO UPDATE SET value=excluded.value, updated_at=excluded.updated_at",
                    (str(k), json.dumps(v), now),
                )
            con.commit()
        finally:
            con.close()
    return get_settings()


def list_bookmarks():
    with _LOCK:
        con = _connect()
        try:
            rows = con.execute("SELECT id, name, path, icon, created_at FROM bookmarks ORDER BY name COLLATE NOCASE").fetchall()
            return [dict(r) for r in rows]
        finally:
            con.close()


def add_bookmark(path, name="", icon="bookmark"):
    p = str(path or "").strip()
    if not p:
        raise ValueError("Path required")
    nm = str(name or "").strip() or os.path.basename(p.rstrip("/")) or p
    with _LOCK:
        con = _connect()
        try:
            con.execute(
                "INSERT INTO bookmarks(name, path, icon, created_at) VALUES(?,?,?,?) "
                "ON CONFLICT(path) DO UPDATE SET name=excluded.name, icon=excluded.icon",
                (nm, p, icon or "bookmark", time.time()),
            )
            con.commit()
        finally:
            con.close()
    return list_bookmarks()


def remove_bookmark(path=None, bid=None):
    with _LOCK:
        con = _connect()
        try:
            if bid is not None:
                con.execute("DELETE FROM bookmarks WHERE id=?", (int(bid),))
            elif path:
                con.execute("DELETE FROM bookmarks WHERE path=?", (str(path),))
            con.commit()
        finally:
            con.close()
    return list_bookmarks()


def add_history(path, name="", is_dir=False, action="opened", size=0, ts=None):
    p = str(path or "").strip()
    if not p:
        return
    nm = str(name or "").strip() or os.path.basename(p.rstrip("/")) or p
    now = float(ts) if ts else time.time()
    with _LOCK:
        con = _connect()
        try:
            con.execute("DELETE FROM history WHERE path=?", (p,))
            con.execute(
                "INSERT INTO history(path, name, is_dir, action, size, ts) VALUES(?,?,?,?,?,?)",
                (p, nm, 1 if is_dir else 0, str(action or "opened"), int(size or 0), now),
            )
            con.execute(
                "DELETE FROM history WHERE id NOT IN (SELECT id FROM history ORDER BY ts DESC LIMIT 500)"
            )
            con.commit()
        finally:
            con.close()


def list_history(limit=200):
    with _LOCK:
        con = _connect()
        try:
            rows = con.execute(
                "SELECT id, path, name, is_dir, action, size, ts FROM history ORDER BY ts DESC LIMIT ?",
                (int(limit),),
            ).fetchall()
            out = []
            for r in rows:
                d = dict(r)
                d["is_dir"] = bool(d["is_dir"])
                d["timestamp"] = d["ts"]
                out.append(d)
            return out
        finally:
            con.close()


def remove_history(paths):
    with _LOCK:
        con = _connect()
        try:
            for p in paths:
                con.execute("DELETE FROM history WHERE path=?", (str(p),))
            con.commit()
        finally:
            con.close()


def clear_history():
    with _LOCK:
        con = _connect()
        try:
            con.execute("DELETE FROM history")
            con.commit()
        finally:
            con.close()


def log_activity(kind, msg, ip="", ok=True):
    with _LOCK:
        con = _connect()
        try:
            con.execute(
                "INSERT INTO activity(ts, kind, msg, ip, ok) VALUES(?,?,?,?,?)",
                (time.time(), str(kind or "event")[:24], str(msg or "")[:300], str(ip or "")[:64], 1 if ok else 0),
            )
            con.execute(
                "DELETE FROM activity WHERE id NOT IN (SELECT id FROM activity ORDER BY id DESC LIMIT 400)"
            )
            con.commit()
        finally:
            con.close()


def list_activity(since=0, limit=150):
    with _LOCK:
        con = _connect()
        try:
            rows = con.execute(
                "SELECT id, ts, kind, msg, ip, ok FROM activity WHERE id > ? ORDER BY id ASC LIMIT ?",
                (int(since or 0), int(limit)),
            ).fetchall()
            return [{**dict(r), "ok": bool(r["ok"])} for r in rows]
        finally:
            con.close()


def get_custom_icons():
    with _LOCK:
        con = _connect()
        try:
            rows = con.execute("SELECT icon_key, mode, value, mime, updated_at FROM custom_icons").fetchall()
            return {r["icon_key"]: dict(r) for r in rows}
        finally:
            con.close()


def set_custom_icon(icon_key, mode, value, mime="image/svg+xml"):
    with _LOCK:
        con = _connect()
        try:
            con.execute(
                "INSERT INTO custom_icons(icon_key, mode, value, mime, updated_at) VALUES(?,?,?,?,?) "
                "ON CONFLICT(icon_key) DO UPDATE SET mode=excluded.mode, value=excluded.value, mime=excluded.mime, updated_at=excluded.updated_at",
                (str(icon_key), str(mode), str(value), str(mime), time.time()),
            )
            con.commit()
        finally:
            con.close()


def delete_custom_icon(icon_key):
    with _LOCK:
        con = _connect()
        try:
            con.execute("DELETE FROM custom_icons WHERE icon_key=?", (str(icon_key),))
            con.commit()
        finally:
            con.close()


def save_sdcard_cache(data):
    with _LOCK:
        con = _connect()
        try:
            con.execute(
                "INSERT INTO sdcard_cache(id, data, updated_at) VALUES(1,?,?) "
                "ON CONFLICT(id) DO UPDATE SET data=excluded.data, updated_at=excluded.updated_at",
                (json.dumps(data), time.time()),
            )
            con.commit()
        finally:
            con.close()


def load_sdcard_cache():
    with _LOCK:
        con = _connect()
        try:
            row = con.execute("SELECT data, updated_at FROM sdcard_cache WHERE id=1").fetchone()
            if not row:
                return None
            return {"data": json.loads(row["data"]), "updated_at": row["updated_at"]}
        finally:
            con.close()


def db_stats():
    with _LOCK:
        con = _connect()
        try:
            tables = ["state", "settings", "bookmarks", "history", "activity", "custom_icons"]
            counts = {t: con.execute(f"SELECT COUNT(*) FROM {t}").fetchone()[0] for t in tables}
            size = os.path.getsize(_DB_PATH) if _DB_PATH and os.path.isfile(_DB_PATH) else 0
            return {"path": os.path.basename(_DB_PATH or "antool.db"), "size": size, "counts": counts}
        finally:
            con.close()


def save_session(token, expires_at):
    if not _DB_PATH:
        return
    now = time.time()
    with _LOCK:
        con = _connect()
        try:
            con.execute("DELETE FROM sessions WHERE expires_at < ?", (now,))
            con.execute(
                "INSERT OR REPLACE INTO sessions(token, expires_at, created_at) VALUES(?,?,?)",
                (token, float(expires_at), now),
            )
            con.commit()
        finally:
            con.close()


def check_session(token):
    if not _DB_PATH or not token:
        return None
    now = time.time()
    with _LOCK:
        con = _connect()
        try:
            row = con.execute("SELECT expires_at FROM sessions WHERE token=?", (token,)).fetchone()
            if not row:
                return None
            exp = float(row["expires_at"])
            if exp < now:
                con.execute("DELETE FROM sessions WHERE token=?", (token,))
                con.commit()
                return None
            return exp
        finally:
            con.close()


def delete_session(token):
    if not _DB_PATH or not token:
        return
    with _LOCK:
        con = _connect()
        try:
            con.execute("DELETE FROM sessions WHERE token=?", (token,))
            con.commit()
        finally:
            con.close()


def clear_sessions():
    if not _DB_PATH:
        return
    with _LOCK:
        con = _connect()
        try:
            con.execute("DELETE FROM sessions")
            con.commit()
        finally:
            con.close()
