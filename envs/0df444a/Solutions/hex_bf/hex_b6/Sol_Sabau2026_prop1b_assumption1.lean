-- Prove2me | solution 1 for Sabau2026.prop1b_assumption1
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T09:10:25.419123+00:00
-- url     : https://prove2.me/submissions/8ef43954-c802-4b4c-8527-12785964fa9b

import Definitions.hex_71.hex_b4.Def_Sabau2026_Defs
import Mathlib
open Sabau2026

theorem solution : Assumption1 W0 := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_fin_three]; simp [W0]; norm_num
  · intro σ
    rw [Matrix.det_fin_three]
    simp [diagOf, W0, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal, Matrix.one_apply]
    cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> norm_num


