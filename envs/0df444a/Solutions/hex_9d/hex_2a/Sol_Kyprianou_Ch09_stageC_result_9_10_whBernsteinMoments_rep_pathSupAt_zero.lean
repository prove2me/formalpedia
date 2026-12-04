-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_pathSupAt_zero
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-03T13:01:04.587969+00:00
-- url     : https://prove2.me/submissions/750f3dce-dbd8-4a8d-975a-a7d8336e1e88

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
    ∀ {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (ω : Ω),
      Kyprianou.Ch09.B1.pathSupAt X ((0 : ℝ≥0) : WithTop ℝ≥0) ω = X 0 ω := by
  intro Ω X ω
  unfold Kyprianou.Ch09.B1.pathSupAt
  have hset : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ ((0 : ℝ≥0) : WithTop ℝ≥0)} = {0} := by
    ext s
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      exact le_antisymm (WithTop.coe_le_coe.mp h) zero_le
    · rintro rfl
      exact le_rfl
  rw [hset, Set.image_singleton, csSup_singleton]
