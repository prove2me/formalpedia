-- Prove2me | solution 2 for DelegatedMenuCore.knapsack_and_section4_margins
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:11.475472+00:00
-- url     : https://prove2.me/submissions/8f05d3a1-2281-41b5-9872-9af53614d7a1

import Mathlib
import Definitions.hex_21.hex_23.Def_DelegatedMenuCore_8D6VHG

open DelegatedMenuCore
theorem solution (S : Int) (hS : 1 ≤ S) :
    ((29 * 100000) * S < (48105 * 70) * S ∧
     (48105 * 61) * S < (30 * 100000) * S ∧
     (30 * 1011) * S < (500 * 61) * S ∧
     (500 * 10110) * S < (5011 * 1011) * S ∧
     (5011 * 2) * S < (1 * 10110) * S) ∧
    (0 < 168034 * S ∧ (1874 * 8) * S < (15 * 1000) * S) := by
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
