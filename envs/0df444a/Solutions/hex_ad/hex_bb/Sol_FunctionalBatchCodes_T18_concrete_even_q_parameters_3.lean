-- Prove2me | solution 3 for FunctionalBatchCodes.T18_concrete_even_q_parameters
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:20.868482+00:00
-- url     : https://prove2.me/submissions/31fb565f-2a17-4597-9a41-583f93d88d80

import Mathlib
import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes
theorem solution :
    projCount 4 2 = 5 ∧ 2 * projCount 4 2 = 10 ∧
    projCount 4 3 = 21 ∧ 2 * projCount 4 3 = 42 ∧
    projCount 8 3 = 73 ∧ 2 * projCount 8 3 = 146 ∧
    projCount 4 4 = 85 ∧ 2 * projCount 4 4 = 170 := by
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
