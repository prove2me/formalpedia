-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45CompletedComapLeV1
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-11-29T13:15:18.851506+00:00
-- url     : https://prove2.me/submissions/473be60c-41b8-4763-a1c5-c78569028a8c

import Mathlib
open MeasureTheory Filter Set
set_option autoImplicit false

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    (f g : Ω → ℝ) (S : MeasurableSpace Ω)
    (hS : MeasurableSpace.comap f inferInstance ≤ S)
    (hNull : MeasurableSpace.generateFrom {A : Set Ω |
      ∃ N : Set Ω, @MeasurableSet Ω m N ∧ P N = 0 ∧ A ⊆ N} ≤ S)
    (hEq : f =ᵐ[P] g) :
    MeasurableSpace.comap g inferInstance ≤ S := by
  letI : MeasurableSpace Ω := m
  have hzero : P {x : Ω | f x ≠ g x} = 0 := by
    have h := (MeasureTheory.ae_iff (μ := P) (p := fun x : Ω => f x = g x)).mp hEq
    simpa using h
  obtain ⟨N, hNsub, hNmeas, hNzero⟩ :=
    MeasureTheory.exists_measurable_superset_of_null (μ := P) hzero
  have hNull' : ∀ A : Set Ω,
      (∃ N : Set Ω, @MeasurableSet Ω m N ∧ P N = 0 ∧ A ⊆ N) → MeasurableSet[S] A :=
    fun A hA => hNull A (MeasurableSpace.measurableSet_generateFrom hA)
  have hNS : MeasurableSet[S] N := hNull' N ⟨N, hNmeas, hNzero, le_rfl⟩
  intro t ht
  obtain ⟨B, hB, hBeq⟩ := MeasurableSpace.measurableSet_comap.mp ht
  rw [← hBeq]
  have hfB : MeasurableSet[S] (f ⁻¹' B) :=
    hS _ (MeasurableSpace.measurableSet_comap.mpr ⟨B, hB, rfl⟩)
  have hdecomp : g ⁻¹' B = (f ⁻¹' B ∩ Nᶜ) ∪ (g ⁻¹' B ∩ N) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union]
    constructor
    · intro hx
      by_cases hxN : x ∈ N
      · exact Or.inr ⟨hx, hxN⟩
      · refine Or.inl ⟨?_, hxN⟩
        have hfg : f x = g x := by
          by_contra hne
          exact hxN (hNsub hne)
        rwa [hfg]
    · rintro (⟨hx, hxN⟩ | ⟨hx, -⟩)
      · have hfg : f x = g x := by
          by_contra hne
          exact hxN (hNsub hne)
        rwa [← hfg]
      · exact hx
  rw [hdecomp]
  exact MeasurableSet.union (hfB.inter hNS.compl)
    (hNull' _ ⟨N, hNmeas, hNzero, Set.inter_subset_right⟩)
