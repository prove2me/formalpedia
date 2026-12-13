-- Prove2me | solution 2 for F141CayleySymAltSNF.bs_core_det_check
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:08.112458+00:00
-- url     : https://prove2.me/submissions/6a02be12-f7ef-4a93-8bb6-be1b207b9812

import Mathlib
theorem solution :
    ((-3 : Int) * 4 = -12) ∧
    ((-6 : Int) * (-32) = 192) ∧
    ((-10 : Int) * (-512) = 5120) ∧
    ((-15 : Int) * 16384 = -245760) := by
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
