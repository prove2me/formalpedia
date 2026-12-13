-- Prove2me | solution 2 for QuantumDivergenceSynchronization.rp_bures_strict_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:06.730574+00:00
-- url     : https://prove2.me/submissions/dae70e69-38b7-4965-b93b-58e12aa15b1c

import Mathlib
theorem solution (D U : Int) (hU : 0 < U) :
    (1 * 2 + 2 * 1 - 2 * 2) * D - 2 * 1 * U = -(2 * U) ∧
    (1 * 2 + 2 * 1 - 2 * 2) * D - 2 * 1 * U < 0 := by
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
