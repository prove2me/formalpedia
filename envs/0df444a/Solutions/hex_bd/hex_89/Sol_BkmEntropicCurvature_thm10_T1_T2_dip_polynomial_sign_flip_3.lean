-- Prove2me | solution 3 for BkmEntropicCurvature.thm10_T1_T2_dip_polynomial_sign_flip
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:40.035654+00:00
-- url     : https://prove2.me/submissions/9d261c69-df7a-4897-92fd-01c3aee0464f

import Mathlib
theorem solution :
    (45 - 48 * 1 - 5 * 1 * 1 = (-8 : Int)) /\
    ((-8 : Int) * 135 = (-1 : Int) * 1080) /\
    (45 * 81 - 48 * 4 * 9 - 5 * 16 = (1837 : Int)) /\
    ((48 : Int) * 48 + 4 * 5 * 45 = 36 * 89) := by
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
