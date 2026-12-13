-- Prove2me | solution 2 for Airr_9Q3TDC.thm4_d4_wv16_combinatorics
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:42.0785+00:00
-- url     : https://prove2.me/submissions/ad0c289e-5273-470b-a97b-77d8dda8b70a

import Mathlib
theorem solution :
    4 + 28 = 32 ∧ 4 + 28 + 2 * 28 = 88 ∧ 32 + 88 = 120 ∧ 8 + 112 = 120 := by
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
