-- Prove2me | solution 3 for QuantumIonChannels.T21_E_zero_absolute_leak_nogo
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:36.126261+00:00
-- url     : https://prove2.me/submissions/f7fa0613-f6a5-43cd-aa2e-cc79ad36cde8

import Mathlib
theorem solution (A y : Int) (hA : A ≥ 1) (_hy : y ≥ 1) :
    16 * y < 16 * (A + y) := by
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
