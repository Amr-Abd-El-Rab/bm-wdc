// Keeps the register opening where the signal is weak: the newest page when there is a connection, the last saved one when not.
const KEEP = 'bmwdc-r1', HOME = '/bm-wdc/';
const LIBS = ['https://fonts.googleapis.com/css2?family=IBM+Plex+Mono:wght@500;700&family=IBM+Plex+Sans:wght@400;600;700&display=swap', 'https://cdn.jsdelivr.net/npm/jsqr@1.4.0/dist/jsQR.js'];
const OK_HOSTS = ['fonts.googleapis.com', 'fonts.gstatic.com', 'cdn.jsdelivr.net'];

self.addEventListener('install', e => e.waitUntil((async () => {
  const c = await caches.open(KEEP);
  await c.add(new Request(HOME, { cache: 'reload' }));
  await Promise.allSettled(LIBS.map(u => c.add(u)));
  await self.skipWaiting();
})()));

self.addEventListener('activate', e => e.waitUntil((async () => {
  for (const k of await caches.keys()) if (k.startsWith('bmwdc-') && k !== KEEP) await caches.delete(k);
  await self.clients.claim();
})()));

// every address on this site is the same app: it reads the tag from the address
async function page() {
  const c = await caches.open(KEEP), saved = await c.match(HOME);
  const fresh = fetch(HOME, { cache: 'no-cache' }).then(r => { if (r.ok) c.put(HOME, r.clone()); return r; });
  if (!saved) return fresh;
  const wait = new Promise(r => setTimeout(r, 2500));
  const got = await Promise.race([fresh.catch(() => null), wait]);
  return got && got.ok ? got : saved.clone();
}
async function library(req) {
  const c = await caches.open(KEEP), saved = await c.match(req);
  if (saved) return saved;
  const r = await fetch(req); if (r.ok) c.put(req, r.clone()); return r;
}
self.addEventListener('fetch', e => {
  const u = new URL(e.request.url); if (e.request.method !== 'GET') return;
  if (e.request.mode === 'navigate' && u.pathname.startsWith(HOME)) e.respondWith(page());
  else if (OK_HOSTS.includes(u.hostname)) e.respondWith(library(e.request));
});
