-- Prove2me | solution 2 for VariableEvenCompatibleZeroSumCore.thm_case2_M_ge_2K
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:21.1154+00:00
-- url     : https://prove2.me/submissions/c99dfdea-770f-4594-993d-b43c1edef47e

import Mathlib
import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore
theorem solution (K M n : Nat)
    (hK : 1 ≤ K) (hn : 4 * K + 2 * M = n) (hidx : 8 * K ≤ n) :
    2 * K ≤ M ∧ 2 ≤ M := by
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
