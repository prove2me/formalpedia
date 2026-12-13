-- Prove2me | solution 2 for FrontierF131.hamming_3_4_core_det
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:06.472395+00:00
-- url     : https://prove2.me/submissions/baa23413-bfb9-4596-ac1e-45e08f12ce7c

import Mathlib
theorem solution :
    let delta := (4 - 1) * 4 * 4 + 4 * (4 - 1) * 4 + 4 * 4 * (4 - 1)
    delta = 144 ∧ 1 * 1 * 4 * 36 = 144 := by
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
