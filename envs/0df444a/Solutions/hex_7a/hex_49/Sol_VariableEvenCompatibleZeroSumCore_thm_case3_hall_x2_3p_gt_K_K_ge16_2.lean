-- Prove2me | solution 2 for VariableEvenCompatibleZeroSumCore.thm_case3_hall_x2_3p_gt_K_K_ge16
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:50.824128+00:00
-- url     : https://prove2.me/submissions/69cf3a8d-354d-4045-8810-b8a927d0858a

import Mathlib
import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore
theorem solution (K Mtot i di d_partner sum_other : Nat)
    (hK : 16 ≤ K) (hM : Mtot ≤ 6) (hi : 2 ≤ i) (hd_pos : 1 ≤ d_partner)
    (hord : d_partner ≤ di)
    (hother_i4 : 4 ≤ i → 3 * di ≤ sum_other) :
    (i ≤ 3 ∧ 3 * i ≤ K - Mtot) ∨ (4 ≤ i ∧ 3 ≤ sum_other) := by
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
