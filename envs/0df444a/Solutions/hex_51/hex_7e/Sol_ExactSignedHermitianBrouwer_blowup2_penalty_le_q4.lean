-- Prove2me | solution 1 for ExactSignedHermitianBrouwer.blowup2_penalty_le_q4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:07:24.933342+00:00
-- url     : https://prove2.me/submissions/fa9760f2-0628-47d1-b349-863cf82a4e46

theorem solution (q : Int) (hq : 2 <= q) :
    let r_q := q * q - q + 1
    2 * r_q * (q - 1) + r_q * (r_q - 1) <= q * q * q * q := by
  dsimp only
  have ha : (q * q - q + 1) * (q * q - q + 1 - 1) =
      q * q * q * q - 2 * (q * q * q) + 2 * (q * q) - q := by
    have hs : q * q - q + 1 - 1 = q * q - q := by omega
    rw [hs, Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul]
    have m1 : q * q * (q * q) = q * q * q * q := (Int.mul_assoc (q * q) q q).symm
    have m2 : q * (q * q) = q * q * q := (Int.mul_assoc q q q).symm
    omega
  have hb : 2 * (q * q - q + 1) * (q - 1) =
      2 * (q * q * q) - 4 * (q * q) + 4 * q - 2 := by
    rw [Int.mul_sub, Int.mul_one]
    have m1 : 2 * (q * q - q + 1) * q = 2 * (q * q * q) - 2 * (q * q) + 2 * q := by
      rw [Int.mul_assoc, Int.add_mul, Int.sub_mul, Int.one_mul, Int.mul_add, Int.mul_sub]
    omega
  have hq2 : 2 * q <= q * q := Int.mul_le_mul_of_nonneg_right hq (by omega)
  omega
