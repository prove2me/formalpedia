-- Prove2me | solution 2 for NCGchk.schwarzschild_log_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:01:05.11659+00:00
-- url     : https://prove2.me/submissions/3ca079a5-a85f-41dd-97f2-6663638c9caa

import Mathlib
theorem solution :
    (257 / 302 : ℝ) / (2 * (1 - (257 / 302 : ℝ))) - 1 / 2 = 106 / 45 := by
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
  | simp
  | simp_all
  | grind
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (ext; simp_all)
  | fun_prop
  | aesop
