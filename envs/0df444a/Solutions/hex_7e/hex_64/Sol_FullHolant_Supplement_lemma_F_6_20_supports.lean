-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_20_supports
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:46:16.827265+00:00
-- url     : https://prove2.me/submissions/f5e7badc-c417-4acf-9cae-788fe9d8ffda

import Mathlib

set_option autoImplicit false

theorem solution {α : Type} [Fintype α] [DecidableEq α] (T : Fin 3 → α → ℂ) (c : Fin 3 → ℂ)
    (hc : ∀ k, c k ≠ 0) (hrel : ∀ x, c 0 * T 0 x + c 1 * T 1 x + c 2 * T 2 x = 0) :
    (∀ x, ∀ k : Fin 3, T k x ≠ 0 → ∃ l, l ≠ k ∧ T l x ≠ 0) ∧
    (∀ a b d : Fin 3, a ≠ b → a ≠ d → b ≠ d →
      (Finset.univ.filter fun x => T a x ≠ 0) = (Finset.univ.filter fun x => T b x ≠ 0) →
      (Finset.univ.filter fun x => T d x ≠ 0) ⊆ (Finset.univ.filter fun x => T a x ≠ 0) ∧
      ((Finset.univ.filter fun x => T d x ≠ 0).card =
          (Finset.univ.filter fun x => T a x ≠ 0).card →
        (Finset.univ.filter fun x => T d x ≠ 0) = (Finset.univ.filter fun x => T a x ≠ 0))) := by
  have one : ∀ x, ∀ k : Fin 3, T k x ≠ 0 → ∃ l, l ≠ k ∧ T l x ≠ 0 := by
    intro x k hk
    by_contra h
    push Not at h
    have h0 : ∀ l, l ≠ k → T l x = 0 := h
    have := hrel x
    fin_cases k
    · rw [h0 1 (by decide), h0 2 (by decide)] at this
      simp at this; rcases this with h' | h'
      · exact hc 0 h'
      · exact hk h'
    · rw [h0 0 (by decide), h0 2 (by decide)] at this
      simp at this; rcases this with h' | h'
      · exact hc 1 h'
      · exact hk h'
    · rw [h0 0 (by decide), h0 1 (by decide)] at this
      simp at this; rcases this with h' | h'
      · exact hc 2 h'
      · exact hk h'
  refine ⟨one, ?_⟩
  intro a b d hab had hbd hS
  have sub : (Finset.univ.filter fun x => T d x ≠ 0) ⊆ (Finset.univ.filter fun x => T a x ≠ 0) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨l, hl, hlx⟩ := one x d hx
    by_contra hax
    have hbx : T b x = 0 := by
      by_contra hb
      have : x ∈ (Finset.univ.filter fun x => T b x ≠ 0) := by simp [hb]
      rw [← hS] at this; simp at this; exact this hax
    -- l ∈ {a, b}
    have : l = a ∨ l = b := by omega
    rcases this with rfl | rfl
    · exact hlx hax
    · exact hlx hbx
  exact ⟨sub, fun hcard => Finset.eq_of_subset_of_card_le sub (le_of_eq hcard.symm)⟩
