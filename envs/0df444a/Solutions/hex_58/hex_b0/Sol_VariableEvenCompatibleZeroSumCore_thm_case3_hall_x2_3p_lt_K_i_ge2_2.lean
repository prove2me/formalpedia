-- Prove2me | solution 2 for VariableEvenCompatibleZeroSumCore.thm_case3_hall_x2_3p_lt_K_i_ge2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:40.549727+00:00
-- url     : https://prove2.me/submissions/ce1e669d-9541-4ae4-9532-e6d5f71cca67

import Mathlib
import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore
theorem solution (K p d1 di d_partner sum_other : Nat)
    (hp : 2 ≤ p) (h3p : 3 * p ≤ K - 1)
    (hord1 : di ≤ d1) (hord2 : d_partner ≤ di)
    (hd1_in : d1 ≤ sum_other)
    (htot : di + d_partner + sum_other = 2 * K - 3 * p) :
    3 ≤ sum_other := by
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
