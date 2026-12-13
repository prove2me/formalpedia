-- Prove2me | solution 3 for QuantumMorphogenesis.T28_sub_unit_diffusion_breaking_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:50.762761+00:00
-- url     : https://prove2.me/submissions/c7f1db9d-b680-4d2c-9bcb-115ac6b84902

import Mathlib
theorem solution :
    -- With g1=-1, g2=2, Delta0=3, b-a=9/2, D1=2, D2=1, J=6:
    -- C1 = 2*2 + 1*(-1) - 6*(9/2) = 4 - 1 - 27 = -24, C2 = 2*1 + 6*6 = 38
    -- 4 * C0 * C2 = 4 * 3 * 38 = 456 < 576 = (-24)^2!
    4 * 3 * (2 * 1 + 6 * 6 : Int) < (-24 : Int) * (-24) := by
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
