-- Prove2me | solution 2 for QuantumMolecularMotors.T32_reentrant_witness_A4_breaks_pietzonka_seifert
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:57.969299+00:00
-- url     : https://prove2.me/submissions/65de6458-7877-432f-adc2-37b9471498e5

import Mathlib
theorem solution :
    (16 * 6 * 16 + 2 * 49) = 2 * 817 ∧
    16 * (16 * 16 + 49) = 2 * 2440 ∧
    3 * 817 > 2440 := by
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
