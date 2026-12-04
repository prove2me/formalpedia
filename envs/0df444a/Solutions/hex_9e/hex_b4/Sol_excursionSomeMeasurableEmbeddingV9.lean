-- Prove2me | solution 1 for excursionSomeMeasurableEmbeddingV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:22:17.044087+00:00
-- url     : https://prove2.me/submissions/e24f9ae6-9e2b-4895-b3b4-eba4f54a696d

import Definitions.hex_c2.hex_31.Def_SurvivalLaw
open MeasureTheory Set Function Kyprianou.Ch06
set_option autoImplicit false

theorem solution :
    MeasurableEmbedding (Option.some : ExcursionMarkV2 → Option ExcursionMarkV2) := by
  refine ⟨fun _ _ h => Option.some.inj h, ?_, ?_⟩
  · intro A hA
    change @MeasurableSet _ Kyprianou.Ch06.instMeasurableSpaceOption_definitions A at hA
    unfold Kyprianou.Ch06.instMeasurableSpaceOption_definitions at hA
    rcases MeasurableSpace.measurableSet_comap.mp hA with ⟨U,hU,rfl⟩
    exact measurable_inr hU
  · intro B hB
    change @MeasurableSet _ Kyprianou.Ch06.instMeasurableSpaceOption_definitions (Option.some '' B)
    unfold Kyprianou.Ch06.instMeasurableSpaceOption_definitions
    apply MeasurableSpace.measurableSet_comap.mpr
    refine ⟨(Sum.inr : ExcursionMarkV2 → Unit ⊕ ExcursionMarkV2) '' B, ?_, ?_⟩
    · apply measurableSet_sum_iff.mpr
      have h1 : Sum.inl ⁻¹' ((Sum.inr : ExcursionMarkV2 → Unit ⊕ ExcursionMarkV2) '' B) = ∅ := by ext a; simp
      have h2 : Sum.inr ⁻¹' ((Sum.inr : ExcursionMarkV2 → Unit ⊕ ExcursionMarkV2) '' B) = B := by ext a; simp
      rw [h1,h2]
      exact ⟨MeasurableSet.empty,hB⟩
    · ext a
      cases a <;> simp
