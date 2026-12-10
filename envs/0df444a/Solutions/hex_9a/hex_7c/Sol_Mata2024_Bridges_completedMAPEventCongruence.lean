-- Prove2me | solution 1 for Mata2024.Bridges.completedMAPEventCongruence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:41:16.647469+00:00
-- url     : https://prove2.me/submissions/4100f880-2c4f-4db4-878c-593bfe92c810

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal symmDiff
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (t : ℝ≥0) (A B : Set Ω)
    (hB : MeasurableSet[S.Fmap i t] B) (h : ∀ᵐ ω ∂S.Pmap i, (ω ∈ A ↔ ω ∈ B)) :
    MeasurableSet[S.Fmap i t] A := by
  let D := B ∆ A
  have hD0 : S.Pmap i D = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [h] with ω hw
    simp [D,Set.mem_symmDiff,hw]
  obtain ⟨Q,hDQ,hQm,hQ0⟩ := exists_measurable_superset_of_null hD0
  have H := hS
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hF⟩ := H
  have hDF : MeasurableSet[S.Fmap i t] D := by
    rw [(hF i).2.2.2 t]
    exact MeasurableSpace.le_def.mp le_sup_right _
      (MeasurableSpace.measurableSet_generateFrom ⟨Q,hQm,hQ0,hDQ⟩)
  have he : B ∆ D = A := symmDiff_right_involutive B A
  exact he ▸ (@MeasurableSet.symmDiff _ (S.Fmap i t) _ _ hB hDF)
