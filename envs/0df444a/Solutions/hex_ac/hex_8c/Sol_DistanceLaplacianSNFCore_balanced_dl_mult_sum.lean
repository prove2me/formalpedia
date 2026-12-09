-- Prove2me | solution 1 for DistanceLaplacianSNFCore.balanced_dl_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:51:32.487028+00:00
-- url     : https://prove2.me/submissions/55a1a7bb-cc85-4703-b796-4b0b9b5d64db

theorem solution (k m : Nat) (hk : 2 <= k) (hm : 2 <= m) :
    (k - 1) + 1 + k * (m - 2) + 1 + (k - 2) + 1 = k * m := by
  have hkm : k * m = k * (m - 2) + 2 * k := by
    have h1 : m = (m - 2) + 2 := by omega
    conv => lhs; rw [h1]
    rw [Nat.mul_add]
    omega
  omega
