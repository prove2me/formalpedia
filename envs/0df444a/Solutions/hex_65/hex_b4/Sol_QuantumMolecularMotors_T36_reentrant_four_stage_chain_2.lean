-- Prove2me | solution 2 for QuantumMolecularMotors.T36_reentrant_four_stage_chain
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:58.767021+00:00
-- url     : https://prove2.me/submissions/4a710cd3-40be-479e-91a8-23ae9b18c090

import Mathlib
theorem solution :
    -1 < 0 ∧ 3 * 32 < 113 ∧ 3 * 817 > 2440 ∧
    3 * (36 * 8 * 16 + 4 * 49) < 24 * (36 * 16 + 49) := by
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
