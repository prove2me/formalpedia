-- Prove2me | solution 2 for QuantumChemotaxis.T29_dephasing_erasure_A_asym_bracket
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:46.764035+00:00
-- url     : https://prove2.me/submissions/dc3e51ab-aa32-48ee-895a-d9c2068152e5

import Mathlib
theorem solution :
    ((37 * 1385 * 1385 * 1385 + 58 * 1385 * 1385 * 1000 -
      59 * 1385 * 1000000 - 128 * 1000000000 : Int) < 0) ∧
    ((37 * 1386 * 1386 * 1386 + 58 * 1386 * 1386 * 1000 -
      59 * 1386 * 1000000 - 128 * 1000000000 : Int) > 0) := by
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
