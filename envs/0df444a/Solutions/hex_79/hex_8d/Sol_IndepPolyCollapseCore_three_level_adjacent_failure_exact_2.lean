-- Prove2me | solution 2 for IndepPolyCollapseCore.three_level_adjacent_failure_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:26.669003+00:00
-- url     : https://prove2.me/submissions/2996a8e2-c30c-4092-a03b-fac83f4c5270

import Mathlib
import Definitions.hex_21.hex_ab.Def_IndepPolyCollapseCore_9NX98X

open IndepPolyCollapseCore
theorem solution :
    isUnimodal (polyT3Level 3 2 4) = true ∧
    isLogConcave (polyT3Level 3 2 4) = false ∧
    intBlt (coeffAt (polyT3Level 3 2 4) 28 * coeffAt (polyT3Level 3 2 4) 28)
      (coeffAt (polyT3Level 3 2 4) 27 * coeffAt (polyT3Level 3 2 4) 29) = true ∧
    intBlt (coeffAt (polyT3Level 3 2 4) 29 * coeffAt (polyT3Level 3 2 4) 29)
      (coeffAt (polyT3Level 3 2 4) 28 * coeffAt (polyT3Level 3 2 4) 30) = true := by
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
