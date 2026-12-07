-- Prove2me | solution 1 for SubmodOrder.inequality_5
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T10:24:39.475885+00:00
-- url     : https://prove2.me/submissions/a46f691d-59e7-4bec-bf35-cb87ea13cae7

import Mathlib
import Definitions.hex_e0.hex_f4.Def_SubmodOrder_marginal
import Definitions.hex_65.hex_6b.Def_SubmodOrder_IsWeakSubmodularOrder
import Definitions.hex_83.hex_30.Def_SubmodOrder_gapSet
import Theorems.hex_e5.hex_75.Thm_SubmodOrder_corollary_2

open SubmodOrder

lemma ineq5_rank_le {α : Type*} {n : ℕ} (π : α ≃ Fin n) (S : Finset α) {x y : α}
    (h : π x ≤ π y) :
    (S.filter fun s => π s < π x).card ≤ (S.filter fun s => π s < π y).card :=
  Finset.card_le_card fun s hs => by
    simp only [Finset.mem_filter] at hs ⊢; exact ⟨hs.1, lt_of_lt_of_le hs.2 h⟩

lemma ineq5_rank_lt {α : Type*} {n : ℕ} (π : α ≃ Fin n) (S : Finset α) {x y : α}
    (hy : y ∈ S) (h : π y < π x) :
    (S.filter fun s => π s < π y).card < (S.filter fun s => π s < π x).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨y, by simp [hy, h], by simp⟩
  · intro s hs
    simp only [Finset.mem_filter] at hs ⊢; exact ⟨hs.1, hs.2.trans h⟩

/-- Strictly smaller rank forces a strictly smaller index. -/
lemma ineq5_lt_of_rank_lt {α : Type*} {n : ℕ} (π : α ≃ Fin n) (S : Finset α) {x y : α}
    (h : (S.filter fun s => π s < π x).card < (S.filter fun s => π s < π y).card) :
    π x < π y := by
  by_contra hc
  exact absurd (ineq5_rank_le π S (not_lt.mp hc)) (not_le.mpr h)

lemma ineq5_rank_lt_card {α : Type*} {n : ℕ} (π : α ≃ Fin n) (S : Finset α) {x : α}
    (hx : x ∈ S) : (S.filter fun s => π s < π x).card < S.card :=
  Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨x, hx, by simp⟩)

theorem solution {α : Type*} [DecidableEq α] {n : ℕ} (π : α ≃ Fin n) (f : Finset α → ℝ)
    (hmono : Monotone f) (hπ : IsWeakSubmodularOrder f π) (S T : Finset α) :
    f T ≤ f (T ∪ S) ∧
      f (T ∪ S) ≤ f S + ∑ j ∈ Finset.range (S.card + 1),
        marginal f (gapSet π S T j) (prefixSet π S j) := by
  refine ⟨hmono Finset.subset_union_left, ?_⟩
  let O : Fin (S.card + 1) → Finset α := fun ℓ => gapSet π S T ℓ.val
  let E : Fin (S.card + 1) → Finset α := fun ℓ => S.filter fun s => (S.filter fun s' => π s' < π s).card = ℓ.val
  have hE : ∀ j, Eprefix E j = prefixSet π S j := by
    intro j
    ext x
    simp only [Eprefix, prefixSet, E, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨i, hi, hxS, hxi⟩
      exact ⟨hxS, by omega⟩
    · rintro ⟨hxS, hxj⟩
      have := ineq5_rank_lt_card π S hxS
      exact ⟨⟨(S.filter fun s => π s < π x).card, by omega⟩, hxj, hxS, rfl⟩
  have hpart : IsInterleavedPartition π O E (T ∪ S) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext x
      simp only [O, E, gapSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · intro hx
        by_cases hxS : x ∈ S
        · have := ineq5_rank_lt_card π S hxS
          exact ⟨⟨(S.filter fun s => π s < π x).card, by omega⟩, Or.inr ⟨hxS, rfl⟩⟩
        · have : (S.filter fun s => π s < π x).card ≤ S.card := Finset.card_filter_le _ _
          exact ⟨⟨(S.filter fun s => π s < π x).card, by omega⟩, Or.inl ⟨⟨hx.resolve_right hxS, hxS⟩, rfl⟩⟩
      · rintro ⟨ℓ, h | h⟩
        · exact Or.inl h.1.1
        · exact Or.inr h.1
    · intro ℓ₁ ℓ₂ hle x hx y hy
      simp only [O, E, gapSet, Finset.mem_filter, Finset.mem_sdiff] at hx hy
      rcases lt_trichotomy (π x) (π y) with h | h | h
      · exact h
      · exact absurd (π.injective h ▸ hy.1) hx.1.2
      · have := ineq5_rank_lt π S hy.1 h
        have hle' : (ℓ₁ : ℕ) ≤ ℓ₂ := hle
        omega
    all_goals
      intro ℓ₁ ℓ₂ hlt x hx y hy
      have hlt' : (ℓ₁ : ℕ) < ℓ₂ := hlt
      simp only [O, E, gapSet, Finset.mem_filter, Finset.mem_sdiff] at hx hy
      exact ineq5_lt_of_rank_lt π S (by omega)
  have key := corollary_2 f π hπ O E (T ∪ S) hpart
  rw [← Fin.sum_univ_eq_sum_range (fun j => marginal f (gapSet π S T j) (prefixSet π S j))]
  have hS : prefixSet π S (S.card + 1) = S := by
    ext x
    simp only [prefixSet, Finset.mem_filter, and_iff_left_iff_imp]
    intro hx; have := ineq5_rank_lt_card π S hx; omega
  rw [hE, hS] at key
  simpa [O, hE] using key
