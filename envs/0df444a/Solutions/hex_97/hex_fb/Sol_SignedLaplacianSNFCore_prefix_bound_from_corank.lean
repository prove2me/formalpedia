-- Prove2me | solution 1 for SignedLaplacianSNFCore.prefix_bound_from_corank
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:18:12.90483+00:00
-- url     : https://prove2.me/submissions/e2d9d49e-e758-49a3-8a80-1e03ff478a67

theorem solution (n m r : Nat) (hmn : n <= m) (hm2 : m <= 2 * n)
    (hr : r <= m - n) : 2 * n - m <= n - r := by omega
