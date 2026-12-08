-- Prove2me | solution 1 for LexTensorStrongSNFCore.turan_lap_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:01:54.95219+00:00
-- url     : https://prove2.me/submissions/41c013a5-bc27-4885-a8f6-4da9429dad61

theorem solution (a m : Nat) (ha : 2 <= a) (hm : 2 <= m) :
    (a - 1) + 1 + a * (m - 2) + 1 + (a - 2) + 1 = a * m := by
  have hm2 : m = (m - 2) + 2 := by omega
  conv => rhs; rw [hm2]
  rw [Nat.mul_add]
  omega
