-- Prove2me | solution 3 for QuantumChemotaxis.T15_saturation_assisted_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:36.30321+00:00
-- url     : https://prove2.me/submissions/e8d0a9a1-5f40-4673-915f-360bf9e5be2e

import Mathlib
theorem solution :
    345 * 3 > 2 * 512 ∧ 3 * (3 + 20) * 5 = 345 ∧ 8 * 8 * 8 = 512 := by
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
