-- Prove2me | solution 2 for QuantumMolecularMotors.T31_reentrant_witness_A2_silenced_sub_poissonian
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:43.711109+00:00
-- url     : https://prove2.me/submissions/ac5661c4-9cb6-4343-a0bf-7fff0bbba113

import Mathlib
theorem solution :
    16 * 16 = 32 * 8 ∧ 8 * (4 * 16 + 49) = 8 * 113 ∧ 0 < 32 ∧ 3 * 32 < 113 := by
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
