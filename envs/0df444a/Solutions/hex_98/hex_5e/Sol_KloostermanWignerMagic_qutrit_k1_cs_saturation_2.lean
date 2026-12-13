-- Prove2me | solution 2 for KloostermanWignerMagic.qutrit_k1_cs_saturation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:30.516347+00:00
-- url     : https://prove2.me/submissions/2aa90400-2413-48ee-9c1e-f57046a2dab4

import Mathlib
theorem solution :
    1 * (3 - 1) * (3 * 3 - 1) = 4 * 4 ∧ 3 * (4 - 1) = 3 * 3 := by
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
