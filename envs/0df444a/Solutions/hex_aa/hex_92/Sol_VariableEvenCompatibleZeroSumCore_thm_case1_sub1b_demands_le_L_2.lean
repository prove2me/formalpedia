-- Prove2me | solution 2 for VariableEvenCompatibleZeroSumCore.thm_case1_sub1b_demands_le_L
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:12.553689+00:00
-- url     : https://prove2.me/submissions/ac028cec-da60-4d68-8df1-1238df5470ff

import Mathlib
import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore
theorem solution (M r1 r2 r3 r4 : Nat)
    (hM : 2 ≤ M) (hr1_lo : 6 ≤ r1) (hr1_hi : r1 ≤ 2 * M)
    (hord12 : r2 ≤ r1) (hord23 : r3 ≤ r2) (hord34 : r4 ≤ r3)
    (hr4_even : r4 % 2 = 0)
    (hsum4 : r1 + r2 + r3 + r4 ≤ 4 * M + 4) :
    (r1 - 4) / 2 ≤ M - 2 ∧ (r2 - 4) / 2 ≤ M - 2 ∧
    (r3 - 4) / 2 ≤ M - 2 ∧ r4 / 2 ≤ M - 2 := by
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
