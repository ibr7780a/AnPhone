/* AnTool Addons — keeps Phone.html's exact style while adding:
   1. Folder-title (#hn) scrollable dropdown (Internal + microSD Plans A-D + Bookmarks)
   2. SQLite last_dir restore & save
   3. Live offline/disconnect monitor (disables CSS if Python drops!)
   4. Live Icon Customizer + organized Quick Settings modal
*/
(() => {
  const esc = s => String(s ?? '').replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
  const fmtB = b => {
    if (!b) return '0 B';
    const u = ['B','KB','MB','GB','TB'];
    let i = 0, v = Number(b);
    while (v >= 1024 && i < u.length - 1) { v /= 1024; i++; }
    return (i ? v.toFixed(1) : v) + ' ' + u[i];
  };
  let iconVer = Date.now();
  let offline = false;

  const setOffline = off => {
    if (offline === off) return;
    offline = off;
    const c1 = document.getElementById('live-css');
    const c2 = document.getElementById('live-override-css');
    // When connection to Python drops, disable live CSS so the app visibly loses its color!
    if (c1) c1.disabled = off;
    if (c2) c2.disabled = off;
    let b = document.getElementById('at-off-bar');
    if (off && !b) {
      b = document.createElement('div');
      b.id = 'at-off-bar';
      b.innerHTML = '<strong>Disconnected from Python server</strong> — live styles paused. <button id="at-reconn" type="button">Reconnect</button>';
      document.body.prepend(b);
      b.querySelector('#at-reconn').onclick = async () => {
        try { await fetch('/api/ping'); setOffline(false); refreshLiveCss(); } catch (_) {}
      };
    } else if (!off && b) {
      b.remove();
    }
  };

  const refreshLiveCss = () => {
    iconVer = Date.now();
    const l = document.getElementById('live-override-css');
    if (l) l.href = '/api/live.css?v=' + iconVer;
  };

  const jreq = async (method, url, body) => {
    const opts = { method, credentials: 'same-origin', headers: { 'X-FV': '1' } };
    if (body !== undefined) {
      opts.headers['Content-Type'] = 'application/json';
      opts.body = JSON.stringify(body);
    }
    let r;
    try { r = await fetch(url, opts); setOffline(false); }
    catch (_) { setOffline(true); throw new Error('Server unreachable'); }
    const d = await r.json().catch(() => ({}));
    if (!r.ok || d.ok === false) throw new Error(d.error || ('HTTP ' + r.status));
    return d;
  };

  const curDir = () => {
    try { return (window.S && S.path) || '/sdcard'; } catch (_) { return '/sdcard'; }
  };

  const goDir = p => {
    try {
      if (typeof window.nav === 'function') window.nav(p);
      jreq('POST', '/api/state', { last_dir: p }).catch(() => {});
    } catch (_) {}
  };

  // --- Folder-title (#hn) Scrollable Dropdown: Internal + microSD (Plans A-D) + Bookmarks ---
  let dd = null;
  const closeDD = () => { if (dd) dd.hidden = true; };

  async function openSwitcher(anchor) {
    if(!document.getElementById('at-dd-fix-style')){const st=document.createElement('style');st.id='at-dd-fix-style';st.textContent='.at-loc-dd{position:fixed;z-index:2600;width:min(336px,calc(100vw - 16px));max-height:min(70dvh,480px);overflow-y:auto;-webkit-overflow-scrolling:touch;background:var(--surface,#161b22);color:var(--text,#f0f6fc);border:1px solid var(--border,#30363d);border-radius:14px;box-shadow:0 18px 48px rgba(0,0,0,.62);padding:8px;backdrop-filter:blur(16px);-webkit-backdrop-filter:blur(16px)} .at-loc-dd[hidden]{display:none!important} .at-sec{display:flex;align-items:center;justify-content:space-between;gap:8px;padding:7px 8px 5px;font-size:.7rem;font-weight:700;letter-spacing:.04em;text-transform:uppercase;color:var(--text2,#8b949e)} .at-item{width:100%;display:flex;align-items:center;gap:10px;padding:9px 10px;border:0;border-radius:10px;background:transparent;color:inherit;text-align:left;cursor:pointer;transition:background .14s} .at-item:hover,.at-item:active{background:var(--surface2,rgba(255,255,255,.08))} .at-item-row{display:flex;align-items:center;gap:4px} .at-ico{width:22px;height:22px;flex-shrink:0;object-fit:contain;opacity:.92} .at-meta{display:flex;flex-direction:column;min-width:0;flex:1} .at-meta b{font-size:.86rem;font-weight:600;white-space:nowrap;overflow:hidden;text-overflow:ellipsis} .at-meta small{font-size:.71rem;color:var(--text2,#8b949e);white-space:nowrap;overflow:hidden;text-overflow:ellipsis} .at-chip{border:1px solid var(--border,#30363d);background:var(--surface2,rgba(255,255,255,.06));color:var(--text,#f0f6fc);border-radius:999px;padding:4px 9px;font-size:.72rem;font-weight:600;cursor:pointer;white-space:nowrap} .at-chip:hover,.at-chip:active{border-color:var(--accent,#d4af37);color:var(--accent,#d4af37)} .at-badge{font-size:.66rem;font-weight:700;padding:2px 7px;border-radius:999px;border:1px solid var(--border,#30363d);color:var(--text2,#8b949e);flex-shrink:0} .at-badge.ok{color:#22c55e;border-color:rgba(34,197,94,.4);background:rgba(34,197,94,.12)} .at-rm{width:28px;height:28px;min-width:28px;border:0;border-radius:999px;background:transparent;color:var(--text2,#8b949e);font-size:1.05rem;cursor:pointer;display:inline-flex;align-items:center;justify-content:center} .at-rm:hover,.at-rm:active{background:rgba(239,68,68,.2);color:#ef4444} .at-empty{padding:8px 10px 10px;font-size:.78rem;color:var(--text2,#8b949e)}';document.head.appendChild(st);}
    if (!dd) {
      dd = document.createElement('div');
      dd.id = 'at-loc-dd';
      dd.className = 'at-loc-dd';
      dd.hidden = true;
      document.body.appendChild(dd);
      document.addEventListener('click', e => {
        if (!dd.hidden && !e.target.closest('#at-loc-dd') && !e.target.closest('#hn')) closeDD();
      });
    }
    if (!dd.hidden) { closeDD(); return; }
    const rect = anchor.getBoundingClientRect();
    dd.style.top = Math.min(window.innerHeight - 80, rect.bottom + 8) + 'px';
    dd.style.left = Math.max(8, Math.min(window.innerWidth - 328, rect.left)) + 'px';
    dd.hidden = false;
    dd.innerHTML = '<div class="at-sec">Loading locations from Python…</div>';

    try {
      const d = await jreq('GET', '/api/nav/locations');
      const here = curDir();
      const isStar = (d.bookmarks || []).some(b => b.path === here);
      let h = `<div class="at-sec"><span>Storage</span><div style="display:flex;gap:6px">
        <button type="button" class="at-chip" id="at-star-cur">${isStar ? '★ Saved' : '☆ Bookmark'}</button>
        <button type="button" class="at-chip" id="at-rescan-sd">Rescan SD</button>
      </div></div>`;
      h += `<button type="button" class="at-item" data-go="${esc(d.internal.path)}">
        <img src="/api/icon/internal?v=${iconVer}" class="at-ico" alt="">
        <span class="at-meta"><b>${esc(d.internal.label)}</b><small>${esc(d.internal.path)}</small></span>
      </button>`;

      if (d.microsd && d.microsd.length) {
        h += `<div class="at-sec"><span>microSD (${d.microsd.length})</span><span class="at-badge ok">Plan ${esc((d.used_plans||[]).join('+'))}</span></div>`;
        d.microsd.forEach(c => {
          h += `<button type="button" class="at-item" data-go="${esc(c.path)}">
            <img src="/api/icon/sdcard?v=${iconVer}" class="at-ico" alt="">
            <span class="at-meta"><b>${esc(c.label)}</b><small>${esc(c.path)}${c.size ? ' · ' + fmtB(c.free) + ' free' : ''}</small></span>
            <span class="at-badge">P${esc(c.plan)}</span>
          </button>`;
        });
      } else {
        h += `<div class="at-sec"><span>microSD</span><span class="at-badge">Not detected</span></div>`;
      }

      h += `<div class="at-sec"><span>Bookmarks (${(d.bookmarks||[]).length})</span></div>`;
      if (d.bookmarks && d.bookmarks.length) {
        d.bookmarks.forEach(b => {
          h += `<div class="at-item-row">
            <button type="button" class="at-item" data-go="${esc(b.path)}" style="flex:1">
              <img src="/api/icon/bookmark?v=${iconVer}" class="at-ico" alt="">
              <span class="at-meta"><b>${esc(b.name)}</b><small>${esc(b.path)}</small></span>
            </button>
            <button type="button" class="at-rm" data-rm="${b.id}" data-path="${esc(b.path)}" title="Remove">×</button>
          </div>`;
        });
      } else {
        h += `<div class="at-empty">No bookmarked folders yet.</div>`;
      }
      h += `<div class="at-sec"><button type="button" class="at-chip" id="at-open-hub" style="width:100%">⚙ Storage · SD Plans · Live Icons · Cache</button></div>`;
      dd.innerHTML = h;

      dd.querySelectorAll('[data-go]').forEach(btn => {
        btn.onclick = () => { closeDD(); goDir(btn.dataset.go); };
      });
      dd.querySelectorAll('[data-rm]').forEach(btn => {
        btn.onclick = async e => {
          e.stopPropagation();
          await jreq('POST', '/api/bookmarks/remove', { id: Number(btn.dataset.rm), path: btn.dataset.path || '' });
          dd.hidden = true; openSwitcher(anchor);
        };
      });
      dd.querySelector('#at-star-cur').onclick = async e => {
        e.stopPropagation();
        if (isStar) await jreq('POST', '/api/bookmarks/remove', { path: here });
        else await jreq('POST', '/api/bookmarks/add', { path: here, name: here.split('/').filter(Boolean).pop() || here });
        dd.hidden = true; openSwitcher(anchor);
      };
      dd.querySelector('#at-rescan-sd').onclick = async e => {
        e.stopPropagation();
        await jreq('GET', '/api/sdcard/scan');
        dd.hidden = true; openSwitcher(anchor);
      };
      dd.querySelector('#at-open-hub').onclick = e => {
        e.stopPropagation(); closeDD(); openHub();
      };
    } catch (e) {
      dd.innerHTML = `<div class="at-sec">${esc(e.message)}</div>`;
    }
  }

  // --- Organized Quick Settings Modal: microSD Plans A-D, Live Icon Customizer, Offline Cache, DB ---
  async function openHub() {
    let ov = document.getElementById('at-hub-ov');
    if (ov) ov.remove();
    ov = document.createElement('div');
    ov.id = 'at-hub-ov';
    ov.innerHTML = `<div class="at-hub">
      <div class="at-hub-h"><b>AnTool Controls</b><button type="button" id="at-hub-x" class="at-rm">×</button></div>
      <div class="at-hub-b" id="at-hub-b">Loading…</div>
    </div>`;
    document.body.appendChild(ov);
    ov.querySelector('#at-hub-x').onclick = () => ov.remove();
    ov.onclick = e => { if (e.target === ov) ov.remove(); };

    const [sd, ic, sr] = await Promise.all([
      jreq('GET', '/api/sdcard/scan'),
      jreq('GET', '/api/icons'),
      jreq('GET', '/api/settings'),
    ]);
    const body = ov.querySelector('#at-hub-b');
    const db = sr.db || {};
    body.innerHTML = `
      <div class="at-card">
        <div class="at-sec"><span>microSD Detection (Plans A–D)</span><button type="button" class="at-chip" id="h-rescan">Rescan</button></div>
        ${(sd.plans||[]).map(p => `<div class="at-line"><span><b>Plan ${p.plan}</b>: ${esc(p.name)}<br><small>${esc(p.error || (p.found + ' found'))}</small></span><span class="at-badge ${p.ok?'ok':''}">${p.ok?'HIT':'skip'}</span></div>`).join('')}
        ${(sd.cards||[]).map(c => `<div class="at-line"><span><b>${esc(c.label)}</b><br><small>${esc(c.path)}</small></span><button type="button" class="at-chip" data-hgo="${esc(c.path)}">Open</button></div>`).join('')}
      </div>
      <div class="at-card">
        <div class="at-sec"><span>Live Icon Customizer (real-time Python CSS)</span><button type="button" class="at-chip" id="h-ic-dl">Refresh Offline Icons</button></div>
        <div class="at-ic-grid">
          ${(ic.base||[]).slice(0,18).map(k => `<button type="button" class="at-ic-tile" data-ick="${esc(k)}"><img src="/api/icon/${esc(k)}?v=${iconVer}" class="at-ico" alt=""><span>${esc(k)}</span></button>`).join('')}
        </div>
        <div id="h-ic-ed"></div>
      </div>
      <div class="at-card">
        <div class="at-sec"><span>Offline Cache & SQLite Database</span><button type="button" class="at-chip" id="h-clr">Clear Cache</button></div>
        <div class="at-line"><span><b>${esc(db.path||'antool.db')}</b><br><small>${fmtB(db.size||0)} · ${db.counts?.history||0} history · ${db.counts?.bookmarks||0} bookmarks</small></span><span class="at-badge ok">Saved</span></div>
      </div>
    `;
    body.querySelectorAll('[data-hgo]').forEach(b => b.onclick = () => { ov.remove(); goDir(b.dataset.hgo); });
    body.querySelector('#h-rescan').onclick = () => openHub();
    body.querySelector('#h-ic-dl').onclick = async () => {
      const r = await jreq('POST', '/api/icons/fetch-offline', {});
      refreshLiveCss();
      alert(`${r.local_total} offline icons ready (${r.online_refreshed} updated online).`);
    };
    body.querySelector('#h-clr').onclick = async () => {
      const r = await jreq('POST', '/api/cache/clear', {});
      alert(`Cleared ${r.removed} cached asset(s).`);
    };
    body.querySelectorAll('[data-ick]').forEach(btn => {
      btn.onclick = () => {
        const key = btn.dataset.ick;
        const ed = body.querySelector('#h-ic-ed');
        const opts = (ic.presets||[]).concat(ic.base||[]);
        ed.innerHTML = `<div class="at-line" style="margin-top:8px;flex-wrap:wrap;gap:6px">
          <b>${esc(key)}</b>
          <select id="he-pre">${opts.map(p => `<option value="${esc(p)}">${esc(p)}</option>`).join('')}</select>
          <input id="he-file" type="file" accept="image/svg+xml,image/png,image/webp" style="max-width:170px">
          <button type="button" class="at-chip" id="he-save">Apply Live</button>
          <button type="button" class="at-chip" id="he-rst">Reset</button>
        </div>`;
        ed.querySelector('#he-rst').onclick = async () => {
          await jreq('POST', '/api/icons/update', { key, mode: 'reset' });
          refreshLiveCss(); openHub();
        };
        ed.querySelector('#he-save').onclick = async () => {
          const f = ed.querySelector('#he-file').files?.[0];
          const pre = ed.querySelector('#he-pre').value;
          if (f) {
            const dataUrl = await new Promise(res => { const rd = new FileReader(); rd.onload = () => res(rd.result); rd.readAsDataURL(f); });
            await jreq('POST', '/api/icons/update', { key, mode: 'file', value: dataUrl });
          } else {
            await jreq('POST', '/api/icons/update', { key, mode: 'preset', value: pre });
          }
          refreshLiveCss(); openHub();
        };
      };
    });
  }

  // --- Wire #hn click + restore last_dir on start + heartbeat ---
  const init = () => {
    const hn = document.getElementById('hn');
    if (hn) {
      hn.style.cursor = 'pointer';
      hn.title = 'Tap to switch Internal, microSD, or Bookmarks';
      hn.addEventListener('click', e => { e.stopPropagation(); openSwitcher(hn); });
    }
    // Restore last folder saved in SQLite
    jreq('GET', '/api/bootstrap').then(b => {
      if (b && b.last_dir && typeof window.nav === 'function' && b.last_dir !== curDir()) {
        window.nav(b.last_dir);
      }
    }).catch(() => {});
    // Persist folder whenever user navigates
    let lastSaved = '';
    setInterval(() => {
      const p = curDir();
      if (p && p !== lastSaved && !offline) {
        lastSaved = p;
        jreq('POST', '/api/state', { last_dir: p }).catch(() => {});
      }
    }, 2500);
    // Heartbeat: drop live CSS if Python server disconnects
    setInterval(async () => {
      if (document.hidden) return;
      try {
        const r = await fetch('/api/ping', { cache: 'no-store' });
        if (r.ok && offline) { setOffline(false); refreshLiveCss(); }
      } catch (_) { setOffline(true); }
    }, 6000);
  };


  // --- APK App Actions Modal, Native Archive Tabs & Lazy Chunked Viewer ---
  const APK_RE = /\.(apk|xapk|apks|apkm|xpk)$/i;
  const ARCH_RE = /\.(7z|zip|rar|tar|tar\.gz|tgz|tar\.bz2|tbz2|tar\.xz|txz|tar\.lz4|tlz4|tar\.zstd|tar\.zst|tzst|emmc\.win|win|f2fs|ext4|7z\.001|part1\.rar|001)$/i;
  const _archCache = new Map();
  const ARCH_CHUNK = 60;

  const archFileType = (n) => {
    if (typeof window.typeOf === 'function') return window.typeOf(n);
    return 'file';
  };

  async function _getArchiveEntries(archPath, force) {
    if (!force && _archCache.has(archPath)) return _archCache.get(archPath);
    const d = await _archFetch('GET', '/api/archive/list?path=' + encodeURIComponent(archPath), null, archPath);
    const data = { entries: d.entries || [], kind: d.kind || 'zip' };
    _archCache.set(archPath, data);
    return data;
  }

  window.AnToolListArchive = async (archPath, subDir) => {
    const { entries, kind } = await _getArchiveEntries(archPath);
    const cwd = String(subDir || '').replace(/^\/+|\/+$/g, '');
    const prefix = cwd ? cwd + '/' : '';
    const dirs = new Set();
    const files = [];
    for (const e of entries) {
      let nm = String(e.name || '').replace(/^\.\//, '');
      if (!nm.startsWith(prefix)) continue;
      const rest = nm.slice(prefix.length);
      if (!rest) continue;
      const slash = rest.indexOf('/');
      if (slash !== -1) dirs.add(rest.slice(0, slash));
      else if (e.is_dir) dirs.add(rest);
      else files.push({ full: e.name, name: rest, size: e.size || 0 });
    }
    const items = [];
    [...dirs].sort((a, b) => a.localeCompare(b)).forEach(dn => {
      items.push({
        n: dn, path: 'arch:' + archPath + '::' + prefix + dn,
        d: true, b: 0, s: 'Folder', m: 0, perm: 'drwxr-xr-x',
        t: 'folder', isArch: 1, archPath, entry: prefix + dn, archKind: kind
      });
    });
    files.sort((a, b) => a.name.localeCompare(b.name)).forEach(f => {
      items.push({
        n: f.name, path: 'arch:' + archPath + '::' + f.full,
        d: false, b: f.size, s: fmtB(f.size), m: 0, perm: '-rw-r--r--',
        t: archFileType(f.name), isArch: 1, archPath, entry: f.full, archKind: kind
      });
    });
    return { items, kind };
  };

  let _activeMounts = [];

  async function _refreshMounts() {
    try {
      const r = await api('GET', '/api/archive/mounts');
      if (r && Array.isArray(r.mounts)) _activeMounts = r.mounts;
    } catch (_) {}
    _updateMountBar();
    if (typeof window.chrome === 'function') window.chrome();
  }

  function _findMountForPath(p) {
    if (!p || typeof p !== 'string') return null;
    for (const m of _activeMounts) {
      if (m.mount_dir && (p === m.mount_dir || p.startsWith(m.mount_dir + '/'))) return m;
    }
    return null;
  }
  window._atMountForPath = _findMountForPath;

  function _updateMountBar() {
    let cur = '';
    try {
      if (typeof S !== 'undefined' && S.tabs && S.tabs[S.act]) cur = S.tabs[S.act].p || '';
    } catch (_) {}
    const m = _findMountForPath(cur);
    const onFiles = (() => { const fg = document.getElementById('fg'); return !fg || fg.offsetParent !== null; })();
    let bar = document.getElementById('at-mount-bar');
    if (!m || !onFiles) {
      if (bar) bar.remove();
      return;
    }
    if (!bar) {
      bar = document.createElement('div');
      bar.id = 'at-mount-bar';
      bar.style.cssText = 'position:fixed;left:50%;transform:translateX(-50%);bottom:76px;z-index:1180;display:flex;align-items:center;gap:8px;max-width:calc(100vw - 24px);background:var(--surface,#161B22);color:var(--text,#C9D1D9);border:1px solid var(--accent,#D4AF37);border-radius:999px;box-shadow:0 10px 30px rgba(0,0,0,.5);padding:6px 10px 6px 14px;font-size:.78rem';
      document.body.appendChild(bar);
    }
    const mid = m.mount_id;
    const archName = m.name || (m.archive || '').split('/').pop() || 'archive';
    bar.dataset.mid = mid;
    const autoLabel = m.writable === false ? 'Read-only' : (m.dirty ? 'Unsaved' : 'Auto-saved');
    const autoColor = m.writable === false ? 'var(--text2,#8B949E)' : (m.dirty ? '#f59e0b' : '#22c55e');
    bar.innerHTML = `
      <i class="fa-solid fa-box-open" style="color:var(--accent,#D4AF37);flex-shrink:0"></i>
      <span style="overflow:hidden;text-overflow:ellipsis;white-space:nowrap;max-width:130px" title="${esc(m.archive)}">${esc(archName)}</span>
      <span style="font-size:.68rem;font-weight:700;color:${autoColor};white-space:nowrap">${autoLabel}</span>
      <button type="button" id="amb-save" class="at-chip" style="background:var(--accent,#D4AF37);color:#0D1117;border-color:transparent;font-weight:600;padding:5px 10px;border-radius:999px;white-space:nowrap">Sync</button>
      <button type="button" id="amb-close" class="at-chip" style="width:28px;height:28px;min-width:28px;padding:0;display:inline-flex;align-items:center;justify-content:center;border-radius:999px;font-size:1rem;line-height:1" title="Close & free temp folder">×</button>
    `;
    bar.querySelector('#amb-save').onclick = async () => {
      const pb = _makeCompBar('saving ' + archName);
      try {
        const res = await api('POST', '/api/archive/sync', { mount_id: mid });
        pb.done(`Saved to ${archName} (${fmtB(res.size || 0)})`);
      } catch (e) {
        pb.fail(e.message || 'Save failed');
      }
    };
    bar.querySelector('#amb-close').onclick = async () => {
      try {
        await api('POST', '/api/archive/unmount', { mount_id: mid });
      } catch (_) {}
      _activeMounts = _activeMounts.filter(x => x.mount_id !== mid);
      bar.remove();
      const parentDir = (m.archive || '').split('/').slice(0, -1).join('/') || '/sdcard';
      if (typeof S !== 'undefined' && Array.isArray(S.tabs) && typeof nav === 'function') {
        if (S.tabs.length > 1) {
          S.tabs.splice(S.act, 1);
          S.act = Math.max(0, S.act - 1);
          nav(S.tabs[S.act].p, 1);
        } else {
          S.tabs[0].p = parentDir;
          nav(parentDir, 1);
        }
      }
      if (window.toast) toast('Temp folder cleared', 1800);
    };
  }

  // Keep mount bar synced when user switches tabs or navigates
  setInterval(_updateMountBar, 700);
  setTimeout(_refreshMounts, 900);

  window.AnToolOpenArchiveTab = async (it) => {
    const archPath = it.archPath || it.path;
    const archName = it.n || archPath.split('/').pop() || 'archive';
    const pb = _makeCompBar('opening ' + archName);
    try {
      const res = await _archFetch('POST', '/api/archive/mount', { path: archPath }, archPath);
      const mountDir = res.mount_dir;
      if (!mountDir) throw new Error('Mount failed');
      _activeMounts = _activeMounts.filter(x => x.mount_id !== res.mount_id);
      _activeMounts.push({
        mount_id: res.mount_id,
        mount_dir: mountDir,
        archive: res.archive || archPath,
        name: res.name || archName,
        kind: res.kind || '',
      });
      pb.done(res.cached ? 'Ready (cached · auto-sync on)' : 'Ready (auto-sync on)');
      if (typeof S !== 'undefined' && Array.isArray(S.tabs) && typeof nav === 'function') {
        if (!S.tabs[S.act]) S.tabs.push({ p: mountDir, id: ++S.tid }), (S.act = S.tabs.length - 1);
        else S.tabs[S.act].p = mountDir;
        nav(mountDir, 1);
      }
      setTimeout(_updateMountBar, 150);
      return true;
    } catch (e) {
      pb.fail(e.message || 'Open failed');
      // Fallback to read-only fast-browse virtual tab if extraction failed
      const target = 'arch:' + archPath + '::';
      if (typeof S !== 'undefined' && Array.isArray(S.tabs) && typeof nav === 'function') {
        if (!S.tabs[S.act]) S.tabs.push({ p: target, id: ++S.tid }), (S.act = S.tabs.length - 1);
        else S.tabs[S.act].p = target;
        nav(target, 1);
        return true;
      }
      openArchiveModal(it);
      return true;
    }
  };

  const ARCH_IMG_RE = /\.(png|jpe?g|gif|webp|bmp|svg|ico|heic|avif)$/i;
  const ARCH_VID_RE = /\.(mp4|mkv|webm|mov|avi|3gp|m4v)$/i;
  const ARCH_AUD_RE = /\.(mp3|wav|ogg|m4a|aac|flac|opus|amr)$/i;
  const ARCH_PDF_RE = /\.pdf$/i;

  function openArchiveMediaViewer(archPath, entry) {
    let ov = document.getElementById('at-hub-ov');
    if (ov) ov.remove();
    const baseName = entry.split('/').pop() || entry;
    const pw = _archPw.get(archPath) || '';
    const rawUrl = `/api/archive/raw?path=${encodeURIComponent(archPath)}&entry=${encodeURIComponent(entry)}${pw ? '&password=' + encodeURIComponent(pw) : ''}`;
    let inner = '';
    if (ARCH_IMG_RE.test(baseName)) {
      inner = `<img src="${rawUrl}" alt="${esc(baseName)}" style="max-width:100%;max-height:70dvh;object-fit:contain;border-radius:10px;display:block;margin:0 auto">`;
    } else if (ARCH_VID_RE.test(baseName)) {
      inner = `<video src="${rawUrl}" controls autoplay playsinline style="width:100%;max-height:70dvh;border-radius:10px;background:#000"></video>`;
    } else if (ARCH_AUD_RE.test(baseName)) {
      inner = `<div style="padding:26px 10px;text-align:center"><i class="fa-solid fa-music fa-2x" style="color:var(--accent);margin-bottom:14px"></i><audio src="${rawUrl}" controls autoplay style="width:100%"></audio></div>`;
    } else if (ARCH_PDF_RE.test(baseName)) {
      inner = `<iframe src="${rawUrl}" style="width:100%;height:70dvh;border:none;border-radius:10px;background:#fff"></iframe>`;
    }
    ov = document.createElement('div');
    ov.id = 'at-hub-ov';
    ov.innerHTML = `<div class="at-hub" id="at-arch-card" style="max-width:680px">
      <div class="at-hub-h">
        <b style="overflow:hidden;text-overflow:ellipsis;white-space:nowrap">${esc(baseName)}</b>
        <div style="display:flex;gap:6px;flex-shrink:0">
          <a class="at-chip" href="${rawUrl}" download="${esc(baseName)}" style="text-decoration:none">Download</a>
          <button type="button" class="at-chip" id="ar-full" title="Fullscreen">⤢</button>
          <button type="button" id="at-hub-x" class="at-rm">×</button>
        </div>
      </div>
      <div class="at-hub-b" style="background:var(--bg,#0D1117)">${inner}</div>
    </div>`;
    document.body.appendChild(ov);
    const card = ov.querySelector('#at-arch-card');
    ov.querySelector('#at-hub-x').onclick = () => ov.remove();
    ov.onclick = e => { if (e.target === ov) ov.remove(); };
    ov.querySelector('#ar-full').onclick = () => {
      card.classList.toggle('at-full');
      ov.classList.toggle('at-full-ov');
      ov.querySelector('#ar-full').textContent = card.classList.contains('at-full') ? '↙' : '⤢';
    };
  }

  async function openArchiveEntryEditor(archPath, entry) {
    if (ARCH_IMG_RE.test(entry) || ARCH_VID_RE.test(entry) || ARCH_AUD_RE.test(entry) || ARCH_PDF_RE.test(entry)) {
      openArchiveMediaViewer(archPath, entry);
      return;
    }
    let ov = document.getElementById('at-hub-ov');
    if (ov) ov.remove();
    ov = document.createElement('div');
    ov.id = 'at-hub-ov';
    const baseName = entry.split('/').pop() || entry;
    ov.innerHTML = `<div class="at-hub" id="at-arch-card">
      <div class="at-hub-h">
        <b style="overflow:hidden;text-overflow:ellipsis;white-space:nowrap">${esc(baseName)}</b>
        <div style="display:flex;gap:6px;flex-shrink:0">
          <button type="button" class="at-chip" id="ar-full" title="Fullscreen">⤢</button>
          <button type="button" class="at-chip" id="ae-save">Save</button>
          <button type="button" id="at-hub-x" class="at-rm">×</button>
        </div>
      </div>
      <div class="at-hub-b" id="ar-body"><div class="at-sec">Loading ${esc(entry)}…</div></div>
    </div>`;
    document.body.appendChild(ov);
    const card = ov.querySelector('#at-arch-card');
    const body = ov.querySelector('#ar-body');
    ov.querySelector('#at-hub-x').onclick = () => ov.remove();
    ov.onclick = e => { if (e.target === ov) ov.remove(); };
    ov.querySelector('#ar-full').onclick = () => {
      card.classList.toggle('at-full');
      ov.classList.toggle('at-full-ov');
      ov.querySelector('#ar-full').textContent = card.classList.contains('at-full') ? '↙' : '⤢';
      const ta = body.querySelector('#ae-ta');
      if (ta) ta.style.minHeight = card.classList.contains('at-full') ? 'calc(100dvh - 150px)' : '';
    };
    try {
      const d = await _archFetch('GET', `/api/archive/read?path=${encodeURIComponent(archPath)}&entry=${encodeURIComponent(entry)}`, null, archPath);
      body.innerHTML = `<div class="at-sec"><span style="overflow:hidden;text-overflow:ellipsis;white-space:nowrap">${esc(entry)}</span></div>
        <textarea id="ae-ta" class="at-arch-ed">${esc(d.content)}</textarea>`;
      ov.querySelector('#ae-save').onclick = async () => {
        try {
          await _archFetch('POST', '/api/archive/save', { path: archPath, entry, content: body.querySelector('#ae-ta').value }, archPath);
          _archCache.delete(archPath);
          if (window.toast) toast('Saved inside archive!', 2600);
        } catch (e) { if (window.toast) toast(e.message, 4500); }
      };
    } catch (e) {
      ov.querySelector('#ae-save').style.display = 'none';
      body.innerHTML = `<div class="at-empty">${esc(e.message)}</div>`;
    }
  }

  function openApkModal(it) {
    let ov = document.getElementById('at-hub-ov');
    if (ov) ov.remove();
    ov = document.createElement('div');
    ov.id = 'at-hub-ov';
    ov.innerHTML = `<div class="at-hub" style="max-width:420px">
      <div class="at-hub-h"><b>App Actions</b><button type="button" id="at-hub-x" class="at-rm">×</button></div>
      <div class="at-hub-b">
        <div><b style="font-size:1.02rem">${esc(it.n)}</b><div class="at-empty" style="padding:3px 0;word-break:break-all">${esc(it.path)} · ${esc(it.s||fmtB(it.b||0))}</div></div>
        <div class="at-apk-acts">
          <button type="button" class="at-btn primary" id="ak-inst">Install</button>
          <button type="button" class="at-btn" id="ak-dl">Download (Chrome notification)</button>
          <button type="button" class="at-btn" id="ak-view">Open as tab (Inspect ZIP)</button>
          <button type="button" class="at-btn" id="ak-ext">Extract to folder</button>
          <button type="button" class="at-btn danger" id="ak-del">Delete</button>
        </div>
      </div>
    </div>`;
    document.body.appendChild(ov);
    ov.querySelector('#at-hub-x').onclick = () => ov.remove();
    ov.onclick = e => { if (e.target === ov) ov.remove(); };
    ov.querySelector('#ak-inst').onclick = async () => {
      ov.remove();
      try {
        const r = await jreq('POST', '/api/apk/install', { path: it.path });
        if (window.toast) toast(r.message || 'Install started', 3500);
      } catch (e) { if (window.toast) toast(e.message, 4500); }
    };
    ov.querySelector('#ak-dl').onclick = () => {
      ov.remove();
      const a = document.createElement('a');
      a.href = '/api/dl?path=' + encodeURIComponent(it.path);
      a.download = it.n; a.rel = 'noopener';
      document.body.appendChild(a); a.click(); a.remove();
      if (window.toast) toast('Downloading ' + it.n, 2000);
    };
    ov.querySelector('#ak-view').onclick = () => { ov.remove(); window.AnToolOpenArchiveTab(it); };
    ov.querySelector('#ak-ext').onclick = async () => {
      ov.remove();
      try {
        if (window.toast) toast('Extracting ' + it.n + '…', 2000);
        const r = await _archFetch('POST', '/api/archive/extract', { path: it.path }, it.path);
        if (window.toast) toast('Extracted to ' + r.dest, 3500);
        if (typeof window.nav === 'function') window.nav(curDir());
      } catch (e) { if (window.toast) toast(e.message, 4500); }
    };
    ov.querySelector('#ak-del').onclick = () => {
      ov.remove();
      if (typeof window.del === 'function') window.del([it]);
    };
  }

  async function openArchiveModal(it) {
    let ov = document.getElementById('at-hub-ov');
    if (ov) ov.remove();
    ov = document.createElement('div');
    ov.id = 'at-hub-ov';
    ov.innerHTML = `<div class="at-hub" id="at-arch-card">
      <div class="at-hub-h">
        <b style="overflow:hidden;text-overflow:ellipsis;white-space:nowrap">${esc(it.n)}</b>
        <div style="display:flex;gap:6px;flex-shrink:0">
          <button type="button" class="at-chip" id="ar-tab" title="Open as Tab">↗ Tab</button>
          <button type="button" class="at-chip" id="ar-full" title="Fullscreen">⤢</button>
          <button type="button" class="at-chip" id="ar-ext">Extract</button>
          <button type="button" class="at-chip" id="ar-dl">Download</button>
          <button type="button" id="at-hub-x" class="at-rm">×</button>
        </div>
      </div>
      <div class="at-hub-b" id="ar-body"><div class="at-sec">Reading archive…</div></div>
    </div>`;
    document.body.appendChild(ov);
    const card = ov.querySelector('#at-arch-card');
    ov.querySelector('#at-hub-x').onclick = () => ov.remove();
    ov.onclick = e => { if (e.target === ov) ov.remove(); };
    ov.querySelector('#ar-tab').onclick = () => { ov.remove(); window.AnToolOpenArchiveTab(it); };
    ov.querySelector('#ar-full').onclick = () => {
      card.classList.toggle('at-full');
      ov.classList.toggle('at-full-ov');
      ov.querySelector('#ar-full').textContent = card.classList.contains('at-full') ? '↙' : '⤢';
    };
    ov.querySelector('#ar-dl').onclick = () => {
      const a = document.createElement('a');
      a.href = '/api/dl?path=' + encodeURIComponent(it.path);
      a.download = it.n; a.rel = 'noopener';
      document.body.appendChild(a); a.click(); a.remove();
    };
    ov.querySelector('#ar-ext').onclick = async () => {
      try {
        if (window.toast) toast('Extracting in background…', 2000);
        const r = await _archFetch('POST', '/api/archive/extract', { path: it.path }, it.path);
        if (window.toast) toast('Extracted to ' + r.dest, 3500);
        if (typeof window.nav === 'function') window.nav(curDir());
      } catch (e) { if (window.toast) toast(e.message, 4500); }
    };

    const body = ov.querySelector('#ar-body');
    let archData = null, cwd = '';
    try {
      archData = await _getArchiveEntries(it.path);
    } catch (e) {
      body.innerHTML = `<div class="at-empty">${esc(e.message)}</div>`;
      return;
    }

    const renderDir = (dir) => {
      cwd = dir.replace(/^\/+|\/+$/g, '');
      const prefix = cwd ? cwd + '/' : '';
      const dirs = new Set();
      const files = [];
      for (const e of archData.entries) {
        let nm = String(e.name || '').replace(/^\.\//, '');
        if (!nm.startsWith(prefix)) continue;
        const rest = nm.slice(prefix.length);
        if (!rest) continue;
        const slash = rest.indexOf('/');
        if (slash !== -1) dirs.add(rest.slice(0, slash));
        else if (e.is_dir) dirs.add(rest);
        else files.push({ full: e.name, name: rest, size: e.size || 0 });
      }
      const rows = [
        ...[...dirs].sort().map(dn => ({ isDir: true, dn, sub: prefix + dn })),
        ...files.sort((a, b) => a.name.localeCompare(b.name)).map(f => ({ isDir: false, ...f }))
      ];
      body.innerHTML = `
        <div class="at-sec">
          <span style="overflow:hidden;text-overflow:ellipsis;white-space:nowrap">${esc(archData.kind.toUpperCase())} · /${esc(cwd)} (${rows.length})</span>
          ${cwd ? '<button type="button" class="at-chip" id="ar-up">← Up</button>' : ''}
        </div>
        <div class="at-arch-list" id="ar-list" style="${card.classList.contains('at-full')?'max-height:calc(100dvh - 130px)':''}"></div>`;
      const listEl = body.querySelector('#ar-list');
      let rendered = 0;
      const rowHTML = r => r.isDir
        ? `<button type="button" class="at-item" data-sub="${esc(r.sub)}"><i class="fa-solid fa-folder" style="color:var(--folder,#E3B341);font-size:1.2rem;width:24px;text-align:center;flex-shrink:0"></i><span class="at-meta"><b>${esc(r.dn)}</b><small>Folder</small></span></button>`
        : `<button type="button" class="at-item" data-ent="${esc(r.full)}"><img src="/api/icon/file?v=${iconVer}" class="at-ico" alt=""><span class="at-meta"><b>${esc(r.name)}</b><small>${fmtB(r.size)}</small></span></button>`;
      const appendChunk = () => {
        if (rendered >= rows.length) return;
        const oldBtn = listEl.querySelector('#ar-more'); if (oldBtn) oldBtn.remove();
        const end = Math.min(rendered + ARCH_CHUNK, rows.length);
        listEl.insertAdjacentHTML('beforeend', rows.slice(rendered, end).map(rowHTML).join(''));
        rendered = end;
        if (rendered < rows.length) {
          const mb = document.createElement('button');
          mb.id = 'ar-more'; mb.type = 'button'; mb.className = 'at-chip';
          mb.style.cssText = 'width:100%;margin:8px 0;padding:8px';
          mb.textContent = `Showing ${rendered} of ${rows.length} · Load more`;
          mb.onclick = appendChunk;
          listEl.appendChild(mb);
        }
      };
      if (!rows.length) listEl.innerHTML = '<div class="at-empty">Empty folder</div>';
      else appendChunk();
      listEl.addEventListener('click', ev => {
        const sub = ev.target.closest('[data-sub]');
        if (sub) return renderDir(sub.dataset.sub);
        const ent = ev.target.closest('[data-ent]');
        if (ent) return openArchiveEntryEditor(it.path, ent.dataset.ent);
      });
      listEl.addEventListener('scroll', () => {
        if (rendered < rows.length && listEl.scrollTop + listEl.clientHeight >= listEl.scrollHeight - 240) appendChunk();
      }, { passive: true });
      const up = body.querySelector('#ar-up');
      if (up) up.onclick = () => { const parts = cwd.split('/'); parts.pop(); renderDir(parts.join('/')); };
    };
    renderDir('');
  }

  window.AnToolOpenSpecial = (it) => {
    if (!it) return false;
    if (it.isArch && !it.d && it.archPath && it.entry) {
      openArchiveEntryEditor(it.archPath, it.entry);
      return true;
    }
    if (!it.n) return false;
    if (APK_RE.test(it.n)) { openApkModal(it); return true; }
    if (ARCH_RE.test(it.n)) { window.AnToolOpenArchiveTab(it); return true; }
    return false;
  };

  // --- Archive Password Store (per-path, never logs user out on 423) ---
  const _archPw = new Map();
  const _askArchPassword = (archPath) => new Promise((resolve) => {
    let ov = document.getElementById('at-pw-ov');
    if (ov) ov.remove();
    ov = document.createElement('div');
    ov.id = 'at-pw-ov';
    ov.className = 'at-hub-ov';
    ov.innerHTML = `<div class="at-hub" style="max-width:360px">
      <div class="at-hub-h"><b>Archive Password</b><button type="button" class="at-rm" id="apw-x">×</button></div>
      <div class="at-hub-b">
        <div class="at-empty" style="padding:2px 0;word-break:break-all">${esc(archPath.split('/').pop())}</div>
        <input type="password" id="apw-inp" placeholder="Enter archive password" style="width:100%;padding:10px 12px;border-radius:10px;border:1px solid var(--border);background:var(--surface2);color:var(--text);font-size:.92rem;outline:none">
        <button type="button" class="at-btn primary" id="apw-go">Unlock Archive</button>
      </div>
    </div>`;
    document.body.appendChild(ov);
    const inp = ov.querySelector('#apw-inp');
    setTimeout(() => inp.focus(), 50);
    const done = (v) => { ov.remove(); resolve(v); };
    ov.querySelector('#apw-x').onclick = () => done(null);
    ov.querySelector('#apw-go').onclick = () => done(inp.value);
    inp.addEventListener('keydown', e => { if (e.key === 'Enter') done(inp.value); });
  });

  async function _archFetch(method, url, body, archPath) {
    const pw = _archPw.get(archPath) || '';
    const opts = { method, credentials: 'same-origin', headers: { 'X-FV': '1' } };
    let fullUrl = url;
    if (method === 'GET' && pw) fullUrl += (url.includes('?') ? '&' : '?') + 'password=' + encodeURIComponent(pw);
    if (method === 'POST') {
      opts.headers['Content-Type'] = 'application/json';
      opts.body = JSON.stringify({ ...(body || {}), password: pw });
    }
    const r = await fetch(fullUrl, opts);
    const j = await r.json().catch(() => ({}));
    if (r.status === 423) {
      const entered = await _askArchPassword(archPath);
      if (entered === null) throw new Error('Password cancelled');
      _archPw.set(archPath, entered);
      return _archFetch(method, url, body, archPath);
    }
    if (!r.ok || j.ok === false) throw new Error(j.error || ('HTTP ' + r.status));
    return j;
  }

  // --- Floating Draggable/Minimizable Compression Progress Pill ---
  function _makeCompBar(label) {
    let el = document.getElementById('at-comp-bar');
    if (el) el.remove();
    el = document.createElement('div');
    el.id = 'at-comp-bar';
    el.style.cssText = 'position:fixed;right:14px;bottom:86px;z-index:1300;width:min(310px,calc(100vw - 28px));background:var(--surface,#161B22);color:var(--text,#C9D1D9);border:1px solid var(--border,#30363D);border-radius:14px;box-shadow:0 14px 40px rgba(0,0,0,.55);padding:10px 12px;cursor:grab;touch-action:none;user-select:none';
    el.innerHTML = `
      <div style="display:flex;align-items:center;gap:8px">
        <b id="acb-t" style="font-size:.82rem;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;flex:1">${/^(opening|saving|extracting)/i.test(label) ? esc(label.charAt(0).toUpperCase() + label.slice(1)) : 'Compressing ' + esc(label)}…</b>
        <button type="button" id="acb-min" class="at-up-btn" title="Minimize">–</button>
      </div>
      <div id="acb-body" style="margin-top:8px">
        <div style="height:6px;border-radius:999px;background:var(--surface2,#21262D);overflow:hidden">
          <div id="acb-fill" style="height:100%;width:12%;border-radius:999px;background:var(--accent,#3FB950);transition:width .35s"></div>
        </div>
        <div id="acb-s" style="font-size:.72rem;color:var(--text2,#8B949E);margin-top:5px">Starting…</div>
      </div>`;
    document.body.appendChild(el);
    const body = el.querySelector('#acb-body');
    const minBtn = el.querySelector('#acb-min');
    minBtn.onclick = e => {
      e.stopPropagation();
      const hidden = body.style.display === 'none';
      body.style.display = hidden ? 'block' : 'none';
      minBtn.textContent = hidden ? '–' : '+';
    };
    let sx = 0, sy = 0, ox = 0, oy = 0, drag = false;
    const down = ev => {
      if (ev.target.closest('button')) return;
      const pt = ev.touches ? ev.touches[0] : ev;
      const r = el.getBoundingClientRect();
      sx = pt.clientX; sy = pt.clientY; ox = r.left; oy = r.top; drag = true;
      el.style.left = ox + 'px'; el.style.top = oy + 'px'; el.style.right = 'auto'; el.style.bottom = 'auto';
    };
    const move = ev => {
      if (!drag) return;
      const pt = ev.touches ? ev.touches[0] : ev;
      el.style.left = Math.max(6, Math.min(window.innerWidth - 80, ox + (pt.clientX - sx))) + 'px';
      el.style.top = Math.max(6, Math.min(window.innerHeight - 44, oy + (pt.clientY - sy))) + 'px';
    };
    const up = () => { drag = false; };
    el.addEventListener('mousedown', down);
    el.addEventListener('touchstart', down, { passive: true });
    window.addEventListener('mousemove', move);
    window.addEventListener('touchmove', move, { passive: true });
    window.addEventListener('mouseup', up);
    window.addEventListener('touchend', up);
    const fill = el.querySelector('#acb-fill');
    const status = el.querySelector('#acb-s');
    const title = el.querySelector('#acb-t');
    let pct = 12;
    const t0 = Date.now();
    const timer = setInterval(() => {
      pct = Math.min(92, pct + (pct < 55 ? 6 : pct < 80 ? 2.5 : 0.7));
      fill.style.width = pct.toFixed(0) + '%';
      const sec = Math.floor((Date.now() - t0) / 1000);
      status.textContent = `Working in background… ${sec}s`;
    }, 600);
    return {
      done(msg) {
        clearInterval(timer);
        fill.style.width = '100%';
        title.textContent = 'Done';
        status.textContent = msg;
        setTimeout(() => { if (el.parentNode) el.remove(); }, 4000);
      },
      fail(err) {
        clearInterval(timer);
        fill.style.width = '100%';
        fill.style.background = '#F85149';
        title.textContent = 'Operation failed';
        status.textContent = err;
        setTimeout(() => { if (el.parentNode) el.remove(); }, 6000);
      }
    };
  }

  // --- Step 2: Interactive Destination Folder Picker ---
  function _pickDestFolder(startDir, titleText) {
    return new Promise((resolve) => {
      let cwd = startDir || '/sdcard';
      let ov = document.getElementById('at-hub-ov');
      if (ov) ov.remove();
      ov = document.createElement('div');
      ov.id = 'at-hub-ov';
      ov.innerHTML = `<div class="at-hub" style="max-width:440px">
        <div class="at-hub-h"><b>${esc(titleText || 'Where to save archive?')}</b><button type="button" id="fp-x" class="at-rm">×</button></div>
        <div class="at-hub-b">
          <div style="display:flex;gap:6px;flex-wrap:wrap">
            <button type="button" class="at-chip" data-q="/sdcard">Internal</button>
            <button type="button" class="at-chip" data-q="/sdcard/Download">Download</button>
            <button type="button" class="at-chip" data-q="/sdcard/Documents">Documents</button>
            <button type="button" class="at-chip" id="fp-up">↑ Up</button>
          </div>
          <div id="fp-path" style="font-size:.78rem;color:var(--accent);font-family:ui-monospace,monospace;word-break:break-all;padding:4px 2px"></div>
          <div id="fp-list" class="at-arch-list" style="max-height:42dvh"></div>
          <button type="button" class="at-btn primary" id="fp-save">Save Here</button>
        </div>
      </div>`;
      document.body.appendChild(ov);
      const pathEl = ov.querySelector('#fp-path');
      const listEl = ov.querySelector('#fp-list');
      const done = val => { ov.remove(); resolve(val); };
      ov.querySelector('#fp-x').onclick = () => done(null);
      ov.onclick = e => { if (e.target === ov) done(null); };
      ov.querySelector('#fp-save').onclick = () => done(cwd);
      ov.querySelectorAll('[data-q]').forEach(b => b.onclick = () => load(b.dataset.q));
      ov.querySelector('#fp-up').onclick = () => {
        const up = cwd.replace(/\/+$/, '').slice(0, cwd.lastIndexOf('/')) || '/';
        load(up);
      };
      async function load(dir) {
        cwd = dir || '/';
        pathEl.textContent = cwd;
        listEl.innerHTML = '<div class="at-empty">Loading folders…</div>';
        try {
          const r = await fetch('/api/list?path=' + encodeURIComponent(cwd), { credentials: 'same-origin' });
          const j = await r.json();
          const dirs = (j.items || []).filter(x => x.d).sort((a, b) => a.n.localeCompare(b.n));
          if (!dirs.length) {
            listEl.innerHTML = '<div class="at-empty">No subfolders here — tap Save Here</div>';
            return;
          }
          listEl.innerHTML = dirs.map(d => `<button type="button" class="at-item" data-d="${esc(d.path)}">
            <i class="fa-solid fa-folder" style="color:var(--folder,#E3B341);font-size:1.2rem;width:24px;text-align:center;flex-shrink:0"></i>
            <span class="at-meta"><b>${esc(d.n)}</b></span>
          </button>`).join('');
          listEl.querySelectorAll('[data-d]').forEach(b => b.onclick = () => load(b.dataset.d));
        } catch (e) {
          listEl.innerHTML = `<div class="at-empty">${esc(e.message)}</div>`;
        }
      }
      load(cwd);
    });
  }

  window.AnToolOpenCompressModal = (pathsInput, defaultDest) => {
    const selected = (typeof S !== 'undefined' && S.sel && S.sel.size) ? [...S.sel] : [];
    const paths = (pathsInput && pathsInput.length) ? pathsInput : (selected.length ? selected : [curDir()]);
    const defaultName = paths.length === 1 ? (paths[0].split('/').filter(Boolean).pop() || 'Archive') : 'Archive';
    const destDir = defaultDest || ((paths.length === 1 && paths[0].includes('/')) ? (paths[0].slice(0, paths[0].lastIndexOf('/')) || '/') : curDir());

    let ov = document.getElementById('at-hub-ov');
    if (ov) ov.remove();
    ov = document.createElement('div');
    ov.id = 'at-hub-ov';
    ov.innerHTML = `<div class="at-hub" style="max-width:440px">
      <div class="at-hub-h"><b>Create / Compress Archive</b><button type="button" id="at-hub-x" class="at-rm">×</button></div>
      <div class="at-hub-b">
        <div class="at-empty" style="padding:0;text-align:left">${paths.length} item(s) selected</div>
        <label style="font-size:.78rem;color:var(--text2)">Archive name
          <input id="cp-name" value="${esc(defaultName)}" style="width:100%;margin-top:4px;padding:9px 11px;border-radius:10px;border:1px solid var(--border);background:var(--surface2);color:var(--text)">
        </label>
        <div style="display:grid;grid-template-columns:1fr 1fr;gap:8px">
          <label style="font-size:.78rem;color:var(--text2)">Format
            <select id="cp-fmt" style="width:100%;margin-top:4px;padding:9px 10px;border-radius:10px;border:1px solid var(--border);background:var(--surface2);color:var(--text)">
              <option value="zip">zip</option>
              <option value="7z">7z</option>
              <option value="tar">tar</option>
              <option value="tar.gz">tar.gz</option>
              <option value="tar.bz2">tar.bz2</option>
              <option value="tar.xz">tar.xz</option>
              <option value="tar.lz4">tar.lz4</option>
              <option value="tar.zstd">tar.zstd</option>
              <option value="rar">rar</option>
              <option value="win">win (TWRP tar)</option>
            </select>
          </label>
          <label style="font-size:.78rem;color:var(--text2)" id="cp-split-wrap">Split volume (optional)
            <input id="cp-split" placeholder="e.g. 100m, 500m, 1g" style="width:100%;margin-top:4px;padding:9px 10px;border-radius:10px;border:1px solid var(--border);background:var(--surface2);color:var(--text)">
          </label>
        </div>
        <label style="font-size:.78rem;color:var(--text2)" id="cp-lvl-wrap">Compression level: <b id="cp-lvl-v" style="color:var(--accent)">6</b>
          <input id="cp-lvl" type="range" min="0" max="9" value="6" style="width:100%;margin-top:4px;accent-color:var(--accent)">
        </label>
        <label style="font-size:.78rem;color:var(--text2)" id="cp-pw-wrap">Password (optional · zip / 7z / rar)
          <input id="cp-pw" type="password" placeholder="Leave empty for no password" style="width:100%;margin-top:4px;padding:9px 11px;border-radius:10px;border:1px solid var(--border);background:var(--surface2);color:var(--text)">
        </label>
        <label id="cp-perm-wrap" style="display:flex;align-items:center;gap:8px;font-size:.84rem;color:var(--text);cursor:pointer">
          <input id="cp-perm" type="checkbox" checked style="width:16px;height:16px;accent-color:var(--accent)"> Preserve file permissions
        </label>
        <button type="button" class="at-btn primary" id="cp-go">Next: Choose Save Folder</button>
      </div>
    </div>`;
    document.body.appendChild(ov);
    ov.querySelector('#at-hub-x').onclick = () => ov.remove();
    ov.onclick = e => { if (e.target === ov) ov.remove(); };
    const fmtEl = ov.querySelector('#cp-fmt');
    const lvlEl = ov.querySelector('#cp-lvl');
    const lvlV = ov.querySelector('#cp-lvl-v');
    const lvlWrap = ov.querySelector('#cp-lvl-wrap');
    const pwWrap = ov.querySelector('#cp-pw-wrap');
    const splitWrap = ov.querySelector('#cp-split-wrap');
    const permWrap = ov.querySelector('#cp-perm-wrap');
    const syncFmt = () => {
      const f = fmtEl.value;
      const isRawTar = (f === 'tar' || f === 'win');
      const isTarFamily = (f === 'tar' || f === 'win' || f.startsWith('tar.'));
      lvlEl.disabled = isRawTar;
      lvlWrap.style.display = isRawTar ? 'none' : 'block';
      splitWrap.style.display = isRawTar ? 'none' : 'block';
      pwWrap.style.display = (f === 'zip' || f === '7z' || f === 'rar') ? 'block' : 'none';
      permWrap.style.display = isTarFamily ? 'flex' : 'none';
    };
    fmtEl.onchange = syncFmt;
    lvlEl.oninput = () => { lvlV.textContent = lvlEl.value === '0' ? '0 (Store)' : lvlEl.value === '9' ? '9 (Ultra)' : lvlEl.value; };
    syncFmt();

    ov.querySelector('#cp-go').onclick = async () => {
      const name = ov.querySelector('#cp-name').value.trim() || defaultName;
      const format = fmtEl.value;
      const level = parseInt(lvlEl.value, 10) || 0;
      const keep_permissions = ov.querySelector('#cp-perm').checked;
      const password = ov.querySelector('#cp-pw').value;
      const split_size = (format === 'tar' || format === 'win') ? '' : ov.querySelector('#cp-split').value.trim();
      ov.remove();

      // Step 2: Pick where to save via visual folder picker
      const targetDir = await _pickDestFolder(destDir, 'Choose folder to save ' + name + '.' + format);
      if (!targetDir) return;

      // Step 3: Run compression in background with draggable/minimizable floating progress bar!
      if (typeof S !== 'undefined' && S.sel) { S.sel.clear(); if (typeof selUI === 'function') selUI(); }
      const bar = _makeCompBar(name + '.' + format);
      jreq('POST', '/api/archive/create', {
        paths, dest_dir: targetDir, name, format, level, keep_permissions, password, split_size,
      }).then(r => {
        const msg = (r.parts && r.parts.length > 1)
          ? `Saved ${r.parts.length} split volumes`
          : 'Saved ' + r.output.split('/').pop();
        bar.done(msg);
        if (window.toast) toast(msg, 3500);
        if (typeof window.nav === 'function' && curDir() === targetDir) window.nav(targetDir);
      }).catch(e => {
        bar.fail(e.message || 'Compression failed');
        if (window.toast) toast(e.message, 4500);
      });
    };
  };

  // --- Make Upload Bar (#upc) Freely Draggable & Minimizable ---
  const wireUploadBar = () => {
    const upc = document.getElementById('upc');
    if (!upc || upc.dataset.atWired) return;
    upc.dataset.atWired = '1';
    upc.classList.add('at-drag');
    const upt = upc.querySelector('.upt');
    if (upt && !upt.querySelector('.at-up-ctrl')) {
      const ctrl = document.createElement('span');
      ctrl.className = 'at-up-ctrl';
      ctrl.innerHTML = '<button type="button" class="at-up-btn" id="at-up-min" title="Minimize/Expand">–</button>';
      upt.appendChild(ctrl);
      ctrl.querySelector('#at-up-min').onclick = (e) => {
        e.stopPropagation();
        upc.classList.toggle('at-min');
        e.target.textContent = upc.classList.contains('at-min') ? '+' : '–';
      };
    }
    let sx = 0, sy = 0, ox = 0, oy = 0, dragging = false;
    const onDown = (ev) => {
      if (ev.target.closest('button')) return;
      const pt = ev.touches ? ev.touches[0] : ev;
      const r = upc.getBoundingClientRect();
      sx = pt.clientX; sy = pt.clientY; ox = r.left; oy = r.top; dragging = true;
      upc.style.left = ox + 'px'; upc.style.top = oy + 'px';
      upc.style.right = 'auto'; upc.style.bottom = 'auto';
      upc.style.transform = 'none';
    };
    const onMove = (ev) => {
      if (!dragging) return;
      const pt = ev.touches ? ev.touches[0] : ev;
      const nx = Math.max(4, Math.min(window.innerWidth - 60, ox + (pt.clientX - sx)));
      const ny = Math.max(4, Math.min(window.innerHeight - 40, oy + (pt.clientY - sy)));
      upc.style.left = nx + 'px'; upc.style.top = ny + 'px';
    };
    const onUp = () => { dragging = false; };
    upc.addEventListener('mousedown', onDown);
    upc.addEventListener('touchstart', onDown, { passive: true });
    window.addEventListener('mousemove', onMove);
    window.addEventListener('touchmove', onMove, { passive: true });
    window.addEventListener('mouseup', onUp);
    window.addEventListener('touchend', onUp);
  };
  setTimeout(wireUploadBar, 400);

  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', init);
  else setTimeout(init, 250);
})();
