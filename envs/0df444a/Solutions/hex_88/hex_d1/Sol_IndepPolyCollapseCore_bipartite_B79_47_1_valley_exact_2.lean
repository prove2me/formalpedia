-- Prove2me | solution 2 for IndepPolyCollapseCore.bipartite_B79_47_1_valley_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:10.567582+00:00
-- url     : https://prove2.me/submissions/22d13a55-12a6-48dc-b9a7-c60bbcc4011f

import Mathlib
import Definitions.hex_21.hex_ab.Def_IndepPolyCollapseCore_9NX98X

open IndepPolyCollapseCore
theorem solution :
    coeffBipB1 79 47 58 < coeffBipB1 79 47 57 ∧
    coeffBipB1 79 47 58 < coeffBipB1 79 47 59 := by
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
