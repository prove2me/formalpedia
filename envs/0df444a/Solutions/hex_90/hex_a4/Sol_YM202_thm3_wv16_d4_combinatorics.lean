-- Prove2me | solution 1 for YM202.thm3_wv16_d4_combinatorics
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T15:05:30.88202+00:00
-- url     : https://prove2.me/submissions/371eb30e-fe03-4ce1-b279-2028bd1fcf7c


theorem solution :
    8 + 112 = 120 ∧ 4 + 4 = 8 ∧ 28 + 28 + 2 * 28 = 112 ∧ 4 + 28 = 32 := by
  first
  | omega
  | decide
  | grind
  | (exact Nat.mul_le_mul_left _ h)
  | (exact Nat.mul_le_mul_right _ h)
