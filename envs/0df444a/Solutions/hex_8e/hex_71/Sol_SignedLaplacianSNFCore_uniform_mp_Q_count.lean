-- Prove2me | solution 1 for SignedLaplacianSNFCore.uniform_mp_Q_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:20:36.526013+00:00
-- url     : https://prove2.me/submissions/bd270005-713e-437a-b253-2c24f258aee3

theorem solution (k m : Nat) (hk : 3 <= k) (hm : 2 <= m) :
    (k - 1) + 1 + k * (m - 2) + 1 + (k - 2) + 1 = k * m := by
  have h1 : k * ((m - 2) + 2) = k * m := by
    have hm2 : (m - 2) + 2 = m := by omega
    rw [hm2]
  rw [Nat.mul_add] at h1
  omega
