-- Prove2me | solution 1 for Kyprianou.Ch08.cadlag_version_uniqueness_core
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-30T13:33:05.266801+00:00
-- url     : https://prove2.me/submissions/b62e3c9d-a302-4b5b-a8f8-f41c3b90cbff

import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.ContinuousOn
import Mathlib.Data.NNReal.Defs
import Theorems.hex_b0.hex_5c.Thm_Kyprianou_Ch08_ae_null_of_pointwise_agreement
import Theorems.hex_38.hex_70.Thm_Kyprianou_Ch08_countable_union_null
import Theorems.hex_d8.hex_bc.Thm_Kyprianou_Ch08_right_cont_dense_transfer
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    {I J : ℝ≥0 → Ω → ℝ},
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ContinuousWithinAt (fun s : ℝ≥0 => I s ω) (Set.Ici t) t) →
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ContinuousWithinAt (fun s : ℝ≥0 => J s ω) (Set.Ici t) t) →
    (∀ t : ℝ≥0, ∀ᵐ ω ∂P, I t ω = J t ω) →
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, I t ω = J t ω := by
  intro Ω _ P I J hrcI hrcJ hag
  have hN1 : P {ω | ¬ (∀ t : ℝ≥0, ContinuousWithinAt (fun s : ℝ≥0 => I s ω) (Set.Ici t) t)} = 0 :=
    Kyprianou.Ch08.ae_null_of_pointwise_agreement P hrcI
  have hN2 : P {ω | ¬ (∀ t : ℝ≥0, ContinuousWithinAt (fun s : ℝ≥0 => J s ω) (Set.Ici t) t)} = 0 :=
    Kyprianou.Ch08.ae_null_of_pointwise_agreement P hrcJ
  have hNq : ∀ q : ℚ, P {ω | I ((q : ℝ).toNNReal) ω ≠ J ((q : ℝ).toNNReal) ω} = 0 := by
    intro q
    exact Kyprianou.Ch08.ae_null_of_pointwise_agreement P (hag ((q : ℝ).toNNReal))
  have hU : P (⋃ q : ℚ, {ω | I ((q : ℝ).toNNReal) ω ≠ J ((q : ℝ).toNNReal) ω}) = 0 :=
    Kyprianou.Ch08.countable_union_null P
      (fun q : ℚ => {ω | I ((q : ℝ).toNNReal) ω ≠ J ((q : ℝ).toNNReal) ω}) hNq
  have hsub : {ω | ¬ (∀ t : ℝ≥0, I t ω = J t ω)} ⊆
      ({ω | ¬ (∀ t : ℝ≥0, ContinuousWithinAt (fun s : ℝ≥0 => I s ω) (Set.Ici t) t)} ∪
        {ω | ¬ (∀ t : ℝ≥0, ContinuousWithinAt (fun s : ℝ≥0 => J s ω) (Set.Ici t) t)} ∪
        (⋃ q : ℚ, {ω | I ((q : ℝ).toNNReal) ω ≠ J ((q : ℝ).toNNReal) ω})) := by
    intro ω hω
    by_cases h1 : (∀ t : ℝ≥0, ContinuousWithinAt (fun s : ℝ≥0 => I s ω) (Set.Ici t) t)
    · by_cases h2 : (∀ t : ℝ≥0, ContinuousWithinAt (fun s : ℝ≥0 => J s ω) (Set.Ici t) t)
      · by_cases h3 : (∀ q : ℚ, I ((q : ℝ).toNNReal) ω = J ((q : ℝ).toNNReal) ω)
        · exfalso
          apply hω
          intro t
          exact Kyprianou.Ch08.right_cont_dense_transfer (h1 t) (h2 t) h3
        · obtain ⟨q, hq⟩ := not_forall.mp h3
          refine Or.inr ?_
          show ω ∈ ⋃ q : ℚ, {x | I ((q : ℝ).toNNReal) x ≠ J ((q : ℝ).toNNReal) x}
          exact Set.mem_iUnion_of_mem (s := fun q : ℚ =>
            {x | I ((q : ℝ).toNNReal) x ≠ J ((q : ℝ).toNNReal) x}) q hq
      · refine Or.inl (Or.inr ?_)
        show ¬ (∀ t : ℝ≥0, ContinuousWithinAt (fun s : ℝ≥0 => J s ω) (Set.Ici t) t)
        exact h2
    · refine Or.inl (Or.inl ?_)
      show ¬ (∀ t : ℝ≥0, ContinuousWithinAt (fun s : ℝ≥0 => I s ω) (Set.Ici t) t)
      exact h1
  apply ae_iff.mpr
  refine le_antisymm ?_ ?_
  · calc P {ω | ¬ (∀ t : ℝ≥0, I t ω = J t ω)} ≤
        P ({ω | ¬ (∀ t : ℝ≥0, ContinuousWithinAt (fun s : ℝ≥0 => I s ω) (Set.Ici t) t)} ∪
           {ω | ¬ (∀ t : ℝ≥0, ContinuousWithinAt (fun s : ℝ≥0 => J s ω) (Set.Ici t) t)} ∪
           (⋃ q : ℚ, {ω | I ((q : ℝ).toNNReal) ω ≠ J ((q : ℝ).toNNReal) ω})) := measure_mono hsub
      _ = 0 := measure_union_null (measure_union_null hN1 hN2) hU
  · calc 0 = P ∅ := measure_empty.symm
       _ ≤ P {ω | ¬ (∀ t : ℝ≥0, I t ω = J t ω)} := measure_mono (Set.empty_subset _)
