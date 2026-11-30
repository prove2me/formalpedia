-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_9_4_avoiding_pairs
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:34:51.000372+00:00
-- url     : https://prove2.me/submissions/64ec2d16-f89b-466b-b058-422b83f9a829

import Mathlib

set_option autoImplicit false

theorem solution
    {α : Type} [DecidableEq α] (V : Finset α) (p₁ p₂ : α) :
    (8 ≤ V.card → ∀ e ab : Finset α, e.card = 2 → ab.card = 2 → ¬ Disjoint e {p₁, p₂} →
      ∃ r : Finset α, r ⊆ V ∧ r.card = 2 ∧ Disjoint r ({p₁, p₂} ∪ e ∪ ab)) ∧
    (∀ W : Finset α, 4 ≤ W.card → p₁ ∉ W → p₂ ∉ W → ∀ (k : α) (ab : Finset α), ab.card = 2 →
      ¬ Disjoint ab {p₁, p₂} →
      ∃ r : Finset α, r ⊆ W ∧ r.card = 2 ∧ Disjoint r ({k} ∪ ab)) := by
  have pick : ∀ (U X : Finset α), X.card + 2 ≤ U.card →
      ∃ r : Finset α, r ⊆ U ∧ r.card = 2 ∧ Disjoint r X := by
    intro U X h
    have hc : 2 ≤ (U \ X).card := by
      have := Finset.le_card_sdiff X U; omega
    obtain ⟨r, hr, hr2⟩ := Finset.exists_subset_card_eq hc
    refine ⟨r, fun x hx => (Finset.mem_sdiff.1 (hr hx)).1, hr2, ?_⟩
    rw [Finset.disjoint_left]; intro x hx hxX
    exact (Finset.mem_sdiff.1 (hr hx)).2 hxX
  refine ⟨?_, ?_⟩
  · intro hV e ab he hab hne
    apply pick
    have h1 : ({p₁, p₂} ∪ e).card ≤ 3 := by
      have hi := Finset.card_union_add_card_inter {p₁, p₂} e
      have hp : ({p₁, p₂} : Finset α).card ≤ 2 := Finset.card_le_two
      have hpos : 1 ≤ ({p₁, p₂} ∩ e).card := by
        apply Finset.card_pos.2
        obtain ⟨x, hx⟩ := Finset.not_disjoint_iff_nonempty_inter.1 hne
        exact ⟨x, by rw [Finset.mem_inter] at hx ⊢; exact ⟨hx.2, hx.1⟩⟩
      omega
    have h2 := Finset.card_union_le ({p₁, p₂} ∪ e) ab
    omega
  · intro W hW h1 h2 k ab hab hne
    obtain ⟨r, hrW, hr2, hrd⟩ := pick W ((({k} ∪ ab) ∩ W)) (by
      have hab' : (ab ∩ W).card ≤ 1 := by
        obtain ⟨x, hx⟩ := Finset.not_disjoint_iff_nonempty_inter.1 hne
        have hxab : x ∈ ab := (Finset.mem_inter.1 hx).1
        have hxW : x ∉ W := by
          rcases Finset.mem_insert.1 (Finset.mem_inter.1 hx).2 with h | h
          · subst h; exact h1
          · rw [Finset.mem_singleton] at h; subst h; exact h2
        have : ab ∩ W ⊆ ab.erase x := by
          intro y hy; rw [Finset.mem_erase]
          exact ⟨fun h => hxW (h ▸ (Finset.mem_inter.1 hy).2), (Finset.mem_inter.1 hy).1⟩
        have := Finset.card_le_card this
        rw [Finset.card_erase_of_mem hxab] at this; omega
      have : ({k} ∪ ab) ∩ W ⊆ {k} ∪ (ab ∩ W) := by
        intro y hy
        rcases Finset.mem_union.1 (Finset.mem_inter.1 hy).1 with h | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨h, (Finset.mem_inter.1 hy).2⟩)
      have := Finset.card_le_card this
      have := Finset.card_union_le {k} (ab ∩ W)
      simp only [Finset.card_singleton] at *
      omega)
    refine ⟨r, hrW, hr2, ?_⟩
    rw [Finset.disjoint_left] at hrd ⊢
    intro x hx hxX
    exact hrd hx (Finset.mem_inter.2 ⟨hxX, hrW hx⟩)
