-- Prove2me | solution 1 for AutobidInapprox.maxcover_csp_encoding
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:21:56.74495+00:00
-- url     : https://prove2.me/submissions/52f7d452-7f7d-4f53-bd65-0469ff2cc0a8

import Mathlib

theorem solution {U ι : Type} [Fintype U] [Fintype ι] [Nonempty ι] [DecidableEq U]
    [DecidableEq ι] (F : ι → Finset U) (q : ℕ) (γ : ℝ) :
    let C : U → Finset (Fin q × ι) := fun u => Finset.univ.filter (fun p => u ∈ F p.2)
    let sat : (Fin q → ι) → ℕ := fun z =>
      (Finset.univ.filter (fun u => ∃ p ∈ C u, z p.1 = p.2)).card
    ((∃ A : Finset ι, A.card ≤ q ∧ A.biUnion F = Finset.univ) → ∃ z, sat z = Fintype.card U) ∧
    ((∀ A : Finset ι, A.card ≤ q → ((A.biUnion F).card : ℝ) ≤ γ * Fintype.card U) →
      ∀ z, (sat z : ℝ) ≤ γ * Fintype.card U) := by
  intro C sat
  refine ⟨?_, ?_⟩
  · rintro ⟨A, hA, hcov⟩
    let z : Fin q → ι := fun i => A.toList.getD i.1 (Classical.arbitrary ι)
    refine ⟨z, ?_⟩
    show (Finset.univ.filter (fun u => ∃ p ∈ C u, z p.1 = p.2)).card = Fintype.card U
    rw [Finset.filter_true_of_mem, Finset.card_univ]
    intro u _
    have hu : u ∈ A.biUnion F := by rw [hcov]; exact Finset.mem_univ u
    obtain ⟨σ, hσA, huσ⟩ := Finset.mem_biUnion.1 hu
    have hσl : σ ∈ A.toList := Finset.mem_toList.2 hσA
    obtain ⟨k, hk, hkσ⟩ := List.mem_iff_getElem.1 hσl
    have hkq : k < q := by
      have := A.length_toList; omega
    refine ⟨(⟨k, hkq⟩, σ), ?_, ?_⟩
    · simp [C, huσ]
    · simp [z, List.getElem?_eq_getElem hk, hkσ]
  · intro hsound z
    have hsub : (Finset.univ.filter (fun u => ∃ p ∈ C u, z p.1 = p.2)) ⊆
        (Finset.univ.image z).biUnion F := by
      intro u hu
      obtain ⟨p, hp, hzp⟩ := (Finset.mem_filter.1 hu).2
      have hp' : u ∈ F p.2 := (Finset.mem_filter.1 hp).2
      exact Finset.mem_biUnion.2 ⟨p.2, Finset.mem_image.2 ⟨p.1, Finset.mem_univ _, hzp⟩, hp'⟩
    have hcard : (Finset.univ.image z).card ≤ q :=
      (Finset.card_image_le).trans (by simp)
    calc (sat z : ℝ) ≤ (((Finset.univ.image z).biUnion F).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ γ * Fintype.card U := hsound _ hcard
