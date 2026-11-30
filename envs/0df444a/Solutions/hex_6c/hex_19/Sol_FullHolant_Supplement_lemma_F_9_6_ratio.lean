-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_9_6_ratio
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:32:27.099778+00:00
-- url     : https://prove2.me/submissions/3659dcbf-c728-4c59-9248-698d08ab9e35

import Mathlib

set_option autoImplicit false

theorem solution (n : ℕ) (hn : 6 ≤ n) (lam : Finset (Fin n) → ℂ)
    (hlam : ∀ e : Finset (Fin n), e.card = 2 → lam e ≠ 0)
    (hrat : ∀ e f : Finset (Fin n), e.card = 2 → f.card = 2 → Disjoint e f →
      lam e = lam f ∨ lam e = 2 * lam f ∨ 2 * lam e = lam f) :
    ∀ e f : Finset (Fin n), e.card = 2 → f.card = 2 → ∃ r : ℝ, 0 < r ∧ lam e = r * lam f := by
  classical
  -- a positive real ratio across disjoint pairs
  have hpos : ∀ e f : Finset (Fin n), e.card = 2 → f.card = 2 → Disjoint e f →
      ∃ r : ℝ, 0 < r ∧ lam e = r * lam f := by
    intro e f he hf hd
    rcases hrat e f he hf hd with h | h | h
    · exact ⟨1, one_pos, by rw [h]; simp⟩
    · exact ⟨2, two_pos, by rw [h]; push_cast; ring⟩
    · refine ⟨1 / 2, by norm_num, ?_⟩
      push_cast; linear_combination h / 2
  intro e f he hf
  -- a pair disjoint from both
  obtain ⟨g, hg, hgc⟩ : ∃ g ⊆ Finset.univ \ (e ∪ f), g.card = 2 := by
    apply Finset.exists_subset_card_eq
    have h1 : (e ∪ f).card ≤ 4 := (Finset.card_union_le e f).trans (by omega)
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hge : Disjoint e g := by
    rw [Finset.disjoint_left]; intro a ha hag
    have := hg hag; simp at this; exact this.1 ha
  have hgf : Disjoint f g := by
    rw [Finset.disjoint_left]; intro a ha hag
    have := hg hag; simp at this; exact this.2 ha
  obtain ⟨r1, hr1, h1⟩ := hpos e g he hgc hge
  obtain ⟨r2, hr2, h2⟩ := hpos f g hf hgc hgf
  refine ⟨r1 / r2, div_pos hr1 hr2, ?_⟩
  rw [h1, h2]
  have : (r2 : ℂ) ≠ 0 := by exact_mod_cast hr2.ne'
  push_cast
  field_simp
