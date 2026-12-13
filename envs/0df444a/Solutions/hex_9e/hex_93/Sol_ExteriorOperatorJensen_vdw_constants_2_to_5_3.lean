-- Prove2me | solution 3 for ExteriorOperatorJensen.vdw_constants_2_to_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:04.380501+00:00
-- url     : https://prove2.me/submissions/b139f154-bbf0-44ba-b7b7-c0e9a734a6ff

import Mathlib
import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen
theorem solution :
    (fact 2 * 2 = 2 ^ 2) ∧
    (fact 3 * 9 = 2 * 3 ^ 3) ∧
    (fact 4 * 32 = 3 * 4 ^ 4) ∧
    (fact 5 * 625 = 24 * 5 ^ 5) := by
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
