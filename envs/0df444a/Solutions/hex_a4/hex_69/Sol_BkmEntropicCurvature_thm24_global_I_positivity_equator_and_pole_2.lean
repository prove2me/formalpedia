-- Prove2me | solution 2 for BkmEntropicCurvature.thm24_global_I_positivity_equator_and_pole
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:38.673063+00:00
-- url     : https://prove2.me/submissions/7252ba10-e2d3-4156-997d-10ba99f0ac36

import Mathlib
theorem solution :
    -- At r = 3/5, ar = 69/100..70/100: r*ar > 0 AND r - (1-r)*ar >= 3/5 - (2/5)*(7/10) = 16/50 > 0!
    (3 * 69 > (0 : Int)) /\ (3 * 10 - 2 * 7 = (16 : Int)) /\ ((16 : Int) > 0) := by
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
