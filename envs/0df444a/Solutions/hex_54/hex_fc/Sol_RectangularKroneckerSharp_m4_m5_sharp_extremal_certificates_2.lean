-- Prove2me | solution 2 for RectangularKroneckerSharp.m4_m5_sharp_extremal_certificates
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:37.325651+00:00
-- url     : https://prove2.me/submissions/aa28104d-cbe5-4bdb-ab9e-c076631a3bf7

import Mathlib
theorem solution :
    (19 - (32 - 21) : Nat) = 8 ∧
    8 < 4 * 4 - 2 * 4 + 2 ∧
    (19 - (36 - 27) : Nat) = 10 ∧
    10 > 8 ∧
    (53 - (76 - 48) : Nat) = 25 ∧
    25 > 5 * 5 - 2 * 5 + 2 := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
