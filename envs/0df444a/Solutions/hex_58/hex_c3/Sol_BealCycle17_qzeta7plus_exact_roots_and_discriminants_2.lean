-- Prove2me | solution 2 for BealCycle17.qzeta7plus_exact_roots_and_discriminants
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:22.431438+00:00
-- url     : https://prove2.me/submissions/e74242f0-48ec-4d7e-8de9-7faeb590379d

import Mathlib
import Definitions.hex_b9.hex_4e.Def_BealCycle17_9C492S

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle17
theorem solution :
    z7EvalCubic (-1) (-2) 1 (0, -1, 0) = (0, 0, 0) ∧
    z7EvalCubic (-1) (-2) 1 (2, 0, -1) = (0, 0, 0) ∧
    z7EvalCubic (-1) (-16) 29 (4, 1, -2) = (0, 0, 0) ∧
    z7EvalCubic 0 (-7) 7 (1, -2, -1) = (0, 0, 0) ∧
    cubicDisc (-1) (-2) 1 = 7 * 7 ∧
    cubicDisc (-1) (-16) 29 = 49 * 49 ∧
    cubicDisc 0 (-7) 7 = 7 * 7 := by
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
