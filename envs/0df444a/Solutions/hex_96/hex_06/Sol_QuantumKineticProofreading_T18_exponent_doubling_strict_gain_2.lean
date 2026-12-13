-- Prove2me | solution 2 for QuantumKineticProofreading.T18_exponent_doubling_strict_gain
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:40:40.053789+00:00
-- url     : https://prove2.me/submissions/df5957c5-9584-43a9-862b-e2d31b2d14b6

import Mathlib
import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading
theorem solution (N : Nat) (hN : 1 ≤ N) :
    N + 1 < 2 * N + 1 ∧ (2 * N + 1) - (N + 1) = N := by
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
