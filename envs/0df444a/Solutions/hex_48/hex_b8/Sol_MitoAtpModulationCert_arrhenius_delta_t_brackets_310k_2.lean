-- Prove2me | solution 2 for MitoAtpModulationCert.arrhenius_delta_t_brackets_310k
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:39.729524+00:00
-- url     : https://prove2.me/submissions/15ff7daf-d4ea-44eb-a7b0-d905ebafbd16

import Mathlib
theorem solution :
    152 * (518200 - 2545) < 310 * 2545 * 100 /\
    310 * 2547 * 100 < 154 * (518200 - 2547) /\
    190 * (414560 - 2545) < 310 * 2545 * 100 /\
    126 * (621840 - 2545) < 310 * 2545 * 100 := by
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
