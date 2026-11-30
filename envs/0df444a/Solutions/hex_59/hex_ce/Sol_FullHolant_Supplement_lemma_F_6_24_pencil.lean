-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_24_pencil
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:10:15.695545+00:00
-- url     : https://prove2.me/submissions/83c68129-e418-4353-afa9-5c98112be895

import Mathlib

set_option autoImplicit false

theorem solution
    {Y : Type} (A B : Y → ℂ) (s t : ℂ) (hst : s ≠ t) :
    ((∀ y, A y - s * B y = 0) → (∀ y, A y - t * B y = 0) → ∀ y, A y = 0 ∧ B y = 0) ∧
    ({y | A y ≠ 0} ∪ {y | B y ≠ 0} = {y | A y - s * B y ≠ 0} ∪ {y | A y - t * B y ≠ 0}) ∧
    (∀ (G : Type) [AddCommGroup G] (U V W : AddSubgroup G),
      (W : Set G) ⊆ (U : Set G) ∪ (V : Set G) → W ≤ U ∨ W ≤ V) := by
  have hst' : s - t ≠ 0 := sub_ne_zero.2 hst
  have pencil : ∀ y, A y - s * B y = 0 → A y - t * B y = 0 → A y = 0 ∧ B y = 0 := by
    intro y h1 h2
    have hB : B y = 0 := by
      have : (s - t) * B y = 0 := by linear_combination h2 - h1
      exact (mul_eq_zero.1 this).resolve_left hst'
    refine ⟨?_, hB⟩
    rw [hB] at h1; simpa using h1
  refine ⟨fun h1 h2 y => pencil y (h1 y) (h2 y), ?_, ?_⟩
  · ext y
    simp only [Set.mem_union, Set.mem_setOf_eq]
    constructor
    · intro h
      by_contra hc
      push_neg at hc
      have := pencil y hc.1 hc.2
      rcases h with h | h
      · exact h this.1
      · exact h this.2
    · intro h
      by_contra hc
      push_neg at hc
      rcases h with h | h
      · exact h (by rw [hc.1, hc.2]; ring)
      · exact h (by rw [hc.1, hc.2]; ring)
  · intro G _ U V W hW
    by_contra hc
    push_neg at hc
    obtain ⟨h1, h2⟩ := hc
    obtain ⟨a, haW, haU⟩ := Set.not_subset.1 h1
    obtain ⟨b, hbW, hbV⟩ := Set.not_subset.1 h2
    have haV : a ∈ V := by
      rcases hW haW with h | h
      · exact absurd h haU
      · exact h
    have hbU : b ∈ U := by
      rcases hW hbW with h | h
      · exact h
      · exact absurd h hbV
    rcases hW (W.add_mem haW hbW) with h | h
    · apply haU
      have := U.sub_mem h hbU
      simpa using this
    · apply hbV
      have := V.sub_mem h haV
      simpa using this
