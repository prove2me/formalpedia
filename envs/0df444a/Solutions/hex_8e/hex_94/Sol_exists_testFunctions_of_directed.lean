-- Prove2me | solution 1 for exists_testFunctions_of_directed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:53:18.852999+00:00
-- url     : https://prove2.me/submissions/796859d2-6d9b-4fd7-b0b8-791ea429f533

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory
theorem _root_.solution {ι : Type*} [Nonempty ι] {Ω : Set ℂ}
    (Ωs : ι → Set ℂ) (hopen : ∀ i, IsOpen (Ωs i)) (hdir : Directed (· ⊆ ·) Ωs)
    (hunion : Ω ⊆ ⋃ i, Ωs i) (V : Submodule ℝ (ℂ → ℝ)) [FiniteDimensional ℝ V]
    (hV : V ≤ testFunctions Ω) : ∃ i, V ≤ testFunctions (Ωs i) := by
  let b := Module.finBasis ℝ V
  let K : Set ℂ := ⋃ k, tsupport (b k : ℂ → ℝ)
  have hK : IsCompact K := isCompact_iUnion fun k => (hV (b k).2).2.1
  have hKΩ : K ⊆ ⋃ i, Ωs i :=
    (Set.iUnion_subset fun k => (hV (b k).2).2.2).trans hunion
  obtain ⟨i, hi⟩ := hK.elim_directed_cover Ωs hopen hKΩ hdir
  refine ⟨i, ?_⟩
  have hspan : V = Submodule.span ℝ (Set.range fun k => (b k : ℂ → ℝ)) := by
    have := b.span_eq
    apply le_antisymm
    · intro u hu
      have hu' : (⟨u, hu⟩ : V) ∈ Submodule.span ℝ (Set.range b) := by rw [this]; trivial
      have := Submodule.apply_mem_span_image_of_mem_span V.subtype hu'
      rw [← Set.range_comp] at this
      simpa [Function.comp_def] using this
    · apply Submodule.span_le.2
      rintro _ ⟨k, rfl⟩
      exact (b k).2
  rw [hspan, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  have hk := hV (b k).2
  exact ⟨hk.1, hk.2.1, fun z hz => hi (Set.mem_iUnion.2 ⟨k, hz⟩)⟩
