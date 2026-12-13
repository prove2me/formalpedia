-- Prove2me | solution 3 for YM135Certs.linear_area_sdpi_and_ltv_certs
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:12.568898+00:00
-- url     : https://prove2.me/submissions/68d53881-6571-4e07-8643-27de0e54a47d

import Mathlib
theorem solution :
    (4 * 10000 - 3 * 100 + 1 == 39701) = true ∧
    (99 * 99 * 99 == 970299) = true ∧
    (2 * 2 - 1 == 3) = true := by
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
