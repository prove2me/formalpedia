-- Prove2me | solution 3 for BesselRatioRiccatiV3.cert_cf_contraction_benchmarks
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:53.390737+00:00
-- url     : https://prove2.me/submissions/f31c35b2-65a0-4c16-b6f0-3bb84f419d95

import Mathlib
theorem solution :
    -- (nu=0, x=2): kappa = 4 / (4 + 4) = 1/2 < 1
    ((2 : Int) ^ 2 * 2 = ((2 * 0 + 2) ^ 2 + 2 ^ 2)) ∧
    -- (nu=1/2, x=3): kappa = 9 / (9 + 9) = 1/2 < 1
    ((3 : Int) ^ 2 * 2 = ((2 * 1 + 2 * 2) / 2) ^ 2 + 3 ^ 2) ∧
    -- (nu=1, x=4): kappa = 16 / (16 + 16) = 1/2 < 1
    ((4 : Int) ^ 2 * 2 = ((2 * 1 + 2) ^ 2 + 4 ^ 2)) := by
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
