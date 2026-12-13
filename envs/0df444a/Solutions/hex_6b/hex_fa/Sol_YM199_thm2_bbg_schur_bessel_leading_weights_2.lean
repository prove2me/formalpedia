-- Prove2me | solution 2 for YM199.thm2_bbg_schur_bessel_leading_weights
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:54.038778+00:00
-- url     : https://prove2.me/submissions/4a54a524-74b2-422e-9304-42304226c7b9

import Mathlib
theorem solution :
    (2 * (2 - 1) * (2 - 0) * (1 - 0) = 4) /\
    (4 = 1 * (2 * 1 * 1) * (2 * 1 * 1)) /\
    (2 * (3 - 1) * (3 - 0) * (1 - 0) = 12) /\
    (12 * 3 = (6 * 1 * 1) * (6 * 1 * 1)) /\
    (2 * (3 - 2) * (3 - 0) * (2 - 0) = 12) /\
    (12 * 12 = (6 * 2 * 1) * (6 * 2 * 1)) /\
    (2 * (4 - 1) * (4 - 0) * (1 - 0) = 24) /\
    (24 * 24 = (24 * 1 * 1) * (24 * 1 * 1)) := by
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
