-- Prove2me | solution 2 for HodgeBraessCore.collapse_beats_1d_graph_floor_examples
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:38.921679+00:00
-- url     : https://prove2.me/submissions/2224d857-bd72-48aa-9a8a-244229c8c437

import Mathlib
import Definitions.hex_3e.hex_58.Def_HodgeBraessCore_8YFBTZ

open HodgeBraessCore
theorem solution :
    9 * (9 * 7 + 3) * (9 * 7 + 3) < 4 ^ 8 - 1 ∧
    9 * (9 * 8 + 3) * (9 * 8 + 3) < 4 ^ 9 - 1 ∧
    9 * (9 * 9 + 3) * (9 * 9 + 3) < 4 ^ 10 - 1 := by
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
