-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_pathSupAt_le_of_forall
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-03T13:01:10.43731+00:00
-- url     : https://prove2.me/submissions/60383a36-0232-4d90-af38-1f85d0299353

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
    ∀ {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (T : WithTop ℝ≥0) (ω : Ω) (c : ℝ),
      (∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ T → X s ω ≤ c) →
      Kyprianou.Ch09.B1.pathSupAt X T ω ≤ c := by
  intro Ω X T ω c hc
  unfold Kyprianou.Ch09.B1.pathSupAt
  apply csSup_le
  · refine ⟨X 0 ω, 0, ?_, rfl⟩
    show ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ T
    cases T using WithTop.recTopCoe with
    | top => exact le_top
    | coe t => exact WithTop.coe_le_coe.mpr zero_le
  · rintro y ⟨s, hs, rfl⟩
    exact hc s hs
