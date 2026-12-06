-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianGameDrawdownNonnegativeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T04:55:50.053572+00:00
-- url     : https://prove2.me/submissions/dceeb3cf-472f-47e6-ad18-9fc24fbdde83

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal
open Kyprianou.Ch09.B1

/-- Pathwise drawdown is nonnegative whenever the running supremum is finite. -/
theorem solution {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (x : ℝ) (w : Ω)
    (hB : ∀ t, BddAbove ((fun s => X s w) '' Icc 0 t)) :
    ∀ t : ℝ≥0, 0 ≤ max x (pathSupAt X (↑t : WithTop ℝ≥0) w) - X t w := by
  intro t
  have hS : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = Icc 0 t := by
    ext s
    exact ⟨fun h => ⟨bot_le, WithTop.coe_le_coe.mp h⟩, fun h => WithTop.coe_le_coe.mpr h.2⟩
  rw [pathSupAt,hS]
  exact sub_nonneg.mpr ((le_csSup (hB t) ⟨t,⟨bot_le,le_rfl⟩,rfl⟩).trans (le_max_right _ _))
