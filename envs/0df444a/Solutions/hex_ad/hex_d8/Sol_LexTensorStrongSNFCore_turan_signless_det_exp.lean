-- Prove2me | solution 1 for LexTensorStrongSNFCore.turan_signless_det_exp
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:03:14.777865+00:00
-- url     : https://prove2.me/submissions/9b0be3ef-fb4f-4ad4-aaae-733767d6cfa0

theorem solution (a m : Nat) (ha : 3 <= a) (hm : 2 <= m) :
    1 + a * (m - 2) + 1 + (a - 2) + 1 = a * m - a + 1 := by
  have hm2 : m = (m - 2) + 2 := by omega
  have ham : a <= a * m := by
    have h1 : 1 <= m := by omega
    calc a = a * 1 := (Nat.mul_one a).symm
      _ <= a * m := Nat.mul_le_mul_left a h1
  have hmul : a * m = a * (m - 2) + 2 * a := by
    conv => lhs; rw [hm2]
    rw [Nat.mul_add, Nat.mul_comm a 2]
  omega
