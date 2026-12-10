-- Prove2me | solution 1 for Mata2024.Bridges.completedObservationEventRepresentative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:36:40.852418+00:00
-- url     : https://prove2.me/submissions/85ea17f2-e4a0-4adc-8826-4dc12518ac6f

import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (F : MeasurableSpace Ω) (A : Set Ω)
    (hA : MeasurableSet[F ⊔ MeasurableSpace.generateFrom
      {S : Set Ω | ∃ N : Set Ω, MeasurableSet[mΩ] N ∧ P N = 0 ∧ S ⊆ N}] A) :
    ∃ B : Set Ω, MeasurableSet[F] B ∧ ∀ᵐ ω ∂P, (ω ∈ A ↔ ω ∈ B) := by
  let V (A : Set Ω) : Prop := ∃ B : Set Ω, MeasurableSet[F] B ∧ ∀ᵐ ω ∂P, (ω ∈ A ↔ ω ∈ B)
  let G : MeasurableSpace Ω := ⟨V,
    ⟨∅,(@MeasurableSet.empty _ F),ae_of_all _ (fun _ => Iff.rfl)⟩,
    ?_,?_⟩
  · have hF : F ≤ G := by
      intro A h
      exact ⟨A,h,ae_of_all _ (fun _ => Iff.rfl)⟩
    have hg : MeasurableSpace.generateFrom
        {S : Set Ω | ∃ N : Set Ω, MeasurableSet[mΩ] N ∧ P N = 0 ∧ S ⊆ N} ≤ G := by
      apply MeasurableSpace.generateFrom_le
      rintro S ⟨N,_,hN,hs⟩
      refine ⟨∅,(@MeasurableSet.empty _ F),?_⟩
      have hzero := measure_mono_null (μ := P) hs hN
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with ω hw
      simp [hw]
    exact (sup_le hF hg) A hA
  · intro T h
    obtain ⟨B,hB,h⟩ := h
    refine ⟨Bᶜ,?_,?_⟩
    · exact F.measurableSet_compl B hB
    · filter_upwards [h] with ω hw
      simpa only [mem_compl_iff] using not_congr hw
  · intro f h
    choose g hM hEq using h
    refine ⟨⋃ n,g n,@MeasurableSet.iUnion _ _ F _ _ hM,?_⟩
    filter_upwards [ae_all_iff.mpr hEq] with ω hw
    simp only [mem_iUnion]
    exact exists_congr hw
