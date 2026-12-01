-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45CompletedNaturalCongrV1
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-30T20:28:24.373714+00:00
-- url     : https://prove2.me/submissions/a7e04582-0cad-4e40-ab86-cfaa22be19ac

import Mathlib
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
open MeasureTheory Filter Set
open scoped NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    (X Y : NNReal → Ω → ℝ) (F : Filtration NNReal m)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (hEq : ∀ t, X t =ᵐ[P] Y t) :
    Kyprianou.Ch03.IsCompletedNaturalFiltration P Y F := by
  -- One direction: natFiltr V is bounded by the NullGen-completion of natFiltr U
  -- when `U =ᵐ[P] V` pointwise. The completion term is written out in full.
  have one_dir : ∀ (U V : NNReal → Ω → ℝ), (∀ u, U u =ᵐ[P] V u) → ∀ t : NNReal,
      PerfCorrMSQ.natFiltr V t ≤ PerfCorrMSQ.natFiltr U t ⊔
        MeasurableSpace.generateFrom
          {A : Set Ω | ∃ N : Set Ω, MeasurableSet N ∧ P N = 0 ∧ A ⊆ N} := by
    intro U V hUV t
    unfold PerfCorrMSQ.natFiltr
    apply iSup₂_le
    intro u hu
    rw [← measurable_iff_comap_le]
    intro B hB
    -- Null superset of the disagreement set.
    have hnull : P {ω | U u ω ≠ V u ω} = 0 := by
      have h : ∀ᵐ ω ∂P, U u ω = V u ω := hUV u
      rw [MeasureTheory.ae_iff] at h
      exact h
    obtain ⟨N, hNsup, hNmeas, hNnull⟩ :=
      exists_measurable_superset_of_null hnull
    have hN_G : MeasurableSet[PerfCorrMSQ.natFiltr U t ⊔
        MeasurableSpace.generateFrom
          {A : Set Ω | ∃ N : Set Ω, MeasurableSet N ∧ P N = 0 ∧ A ⊆ N}] N :=
      MeasurableSpace.GenerateMeasurable.basic _ (Or.inr
        (MeasurableSpace.measurableSet_generateFrom ⟨N, hNmeas, hNnull, Subset.rfl⟩))
    have hsub_G : ∀ A : Set Ω, A ⊆ N →
        MeasurableSet[PerfCorrMSQ.natFiltr U t ⊔
          MeasurableSpace.generateFrom
            {A : Set Ω | ∃ N : Set Ω, MeasurableSet N ∧ P N = 0 ∧ A ⊆ N}] A := by
      intro A hA
      exact MeasurableSpace.GenerateMeasurable.basic _ (Or.inr
        (MeasurableSpace.measurableSet_generateFrom ⟨N, hNmeas, hNnull, hA⟩))
    have hX_G : MeasurableSet[PerfCorrMSQ.natFiltr U t ⊔
        MeasurableSpace.generateFrom
          {A : Set Ω | ∃ N : Set Ω, MeasurableSet N ∧ P N = 0 ∧ A ⊆ N}] (U u ⁻¹' B) := by
      have hcomap : MeasurableSpace.comap (U u) inferInstance ≤
          PerfCorrMSQ.natFiltr U t := by
        unfold PerfCorrMSQ.natFiltr
        refine le_trans (le_iSup (fun _ : u ≤ t =>
          MeasurableSpace.comap (U u) inferInstance) hu) ?_
        exact le_iSup (fun u => ⨆ _ : u ≤ t,
          MeasurableSpace.comap (U u) inferInstance) u
      exact MeasurableSpace.GenerateMeasurable.basic _ (Or.inl (hcomap _ ⟨B, hB, rfl⟩))
    have hdecomp : V u ⁻¹' B = (U u ⁻¹' B ∩ Nᶜ) ∪ (V u ⁻¹' B ∩ N) := by
      ext ω
      simp only [mem_union, mem_inter_iff, mem_preimage, mem_compl_iff]
      constructor
      · intro hω
        by_cases hωN : ω ∈ N
        · exact Or.inr ⟨hω, hωN⟩
        · refine Or.inl ⟨?_, hωN⟩
          have heq : U u ω = V u ω :=
            of_not_not (fun hne => hωN (hNsup hne))
          rw [heq]
          exact hω
      · rintro (⟨hω, hωN⟩ | ⟨hω, -⟩)
        · have heq : U u ω = V u ω :=
            of_not_not (fun hne => hωN (hNsup hne))
          rw [← heq]
          exact hω
        · exact hω
    rw [hdecomp]
    exact (hX_G.inter hN_G.compl).union (hsub_G _ inter_subset_right)
  have hEqFiltr : ∀ t : NNReal,
      PerfCorrMSQ.natFiltr X t ⊔
        MeasurableSpace.generateFrom
          {A : Set Ω | ∃ N : Set Ω, MeasurableSet N ∧ P N = 0 ∧ A ⊆ N} =
      PerfCorrMSQ.natFiltr Y t ⊔
        MeasurableSpace.generateFrom
          {A : Set Ω | ∃ N : Set Ω, MeasurableSet N ∧ P N = 0 ∧ A ⊆ N} := by
    intro t
    apply le_antisymm
    · exact sup_le (one_dir Y X (fun u => (hEq u).symm) t) le_sup_right
    · exact sup_le (one_dir X Y hEq t) le_sup_right
  intro t
  rw [hF t, hEqFiltr t]
