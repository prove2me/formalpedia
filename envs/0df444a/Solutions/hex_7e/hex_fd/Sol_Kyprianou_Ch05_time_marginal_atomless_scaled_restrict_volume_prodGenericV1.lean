-- Prove2me | solution 1 for Kyprianou.Ch05.time_marginal_atomless_scaled_restrict_volume_prodGenericV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:00:26.329096+00:00
-- url     : https://prove2.me/submissions/58b1143b-d66a-4f2f-bba2-1d479cff9e40

import Mathlib

open MeasureTheory
open scoped ENNReal
theorem solution
    {E : Type} [MeasurableSpace E] (ν : Measure E) [SFinite ν]
    (S : Set (ℝ × E)) (c : ℝ≥0∞) :
    NullSingletonClass
      ((c • (((volume : Measure ℝ).prod ν).restrict S)).map Prod.fst) := by
  refine ⟨fun t => ?_⟩
  rw [Measure.map_apply measurable_fst (measurableSet_singleton t)]
  have hac : c • (((volume : Measure ℝ).prod ν).restrict S) ≪ (volume : Measure ℝ).prod ν :=
    (Measure.AbsolutelyContinuous.smul_left Measure.restrict_le_self.absolutelyContinuous c)
  apply hac
  have : Prod.fst ⁻¹' ({t} : Set ℝ) = ({t} : Set ℝ) ×ˢ (Set.univ : Set E) := by
    ext p; simp
  rw [this, Measure.prod_prod]
  simp
