-- Prove2me | solution 2 for ExactSignedHermitianBrouwer.cert_nagura_universal_floor
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:21.848623+00:00
-- url     : https://prove2.me/submissions/fd6a21a1-f10a-475e-893b-418d8bff8d57

import Mathlib
theorem solution :
    ((156 : Nat) ^ 3 < 2 * 125 ^ 3) ∧
    (6 * 125 - 324 = 426) ∧
    ((852 : Nat) ^ 3 > 2 * 675 ^ 3) ∧
    (2 * 25 ^ 3 = 31250) := by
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
