-- Prove2me | solution 1 for GlobalTheory.ResLine.exists_equiv_reps
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T09:44:38.267178+00:00
-- url     : https://prove2.me/submissions/bc30f754-239a-4974-9da6-a9638318ce15

import Mathlib

open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology

theorem solution {G : Type} [Group G] (Γ Λ : Subgroup G) (T : Set Γ)
    (hT : ∀ γ : Γ, ∃! t, t ∈ T ∧ ((γ * t⁻¹ : Γ) : G) ∈ Λ) (γ : Γ) :
    ∃ π : T ≃ T, ∀ i : T, ((i.1 * γ * (π i).1⁻¹ : Γ) : G) ∈ Λ := by
  have hex : ∀ i : T, ∃ t : T, (((i.1 * γ) * t.1⁻¹ : Γ) : G) ∈ Λ := fun i => by
    obtain ⟨t, ⟨htT, ht⟩, _⟩ := hT (i.1 * γ); exact ⟨⟨t, htT⟩, ht⟩
  choose π hπ using hex
  have uniq : ∀ γ' : Γ, ∀ s t : T, ((γ' * s.1⁻¹ : Γ) : G) ∈ Λ → ((γ' * t.1⁻¹ : Γ) : G) ∈ Λ → s = t :=
    fun γ' s t hs ht => Subtype.ext ((hT γ').unique ⟨s.2, hs⟩ ⟨t.2, ht⟩)
  have inj : Function.Injective π := by
    intro i j hij
    apply uniq i.1 i j
    · simp
    · have h1 := hπ i
      have h2 := hπ j
      rw [hij] at h1
      have := Λ.mul_mem h1 (Λ.inv_mem h2)
      convert this using 1; push_cast; group
  have surj : Function.Surjective π := by
    intro t
    obtain ⟨s, ⟨hsT, hs⟩, _⟩ := hT (t.1 * γ⁻¹)
    refine ⟨⟨s, hsT⟩, uniq (s * γ) _ t (hπ ⟨s, hsT⟩) ?_⟩
    have := Λ.inv_mem hs
    convert this using 1; push_cast; group
  exact ⟨Equiv.ofBijective π ⟨inj, surj⟩, hπ⟩
