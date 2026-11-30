-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_14_parity_pairs
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:35:34.883135+00:00
-- url     : https://prove2.me/submissions/f624a2c7-074e-4dc4-bcc6-98a4470199b8

import Mathlib

set_option autoImplicit false

theorem solution :
    (∀ x y : Fin 4 → Bool,
      (Even (Finset.univ.filter (fun k => x k = true)).card ↔
        ¬ Even (Finset.univ.filter (fun k => y k = true)).card) →
      ∃ i j : Fin 4, i ≠ j ∧ x i = x j ∧ y i = y j) ∧
    (∀ (n : ℕ), 5 ≤ n → ∀ x y : Fin n → Bool, ∃ i j : Fin n, i ≠ j ∧ x i = x j ∧ y i = y j) ∧
    (∀ (n : ℕ) (x : Fin n → Bool) (i j : Fin n), i ≠ j → x i = x j →
      (Even ((Finset.univ \ {i, j}).filter (fun k => x k = true)).card ↔
        Even (Finset.univ.filter (fun k => x k = true)).card)) := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro n hn x y
    have hc : Fintype.card (Bool × Bool) < Fintype.card (Fin n) := by simp; omega
    obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k => (x k, y k)) hc
    exact ⟨i, j, hij, (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
  · intro n x i j hij hx
    have hsplit : Finset.univ.filter (fun k => x k = true) =
        ((Finset.univ \ {i, j}).filter (fun k => x k = true)) ∪
          (({i, j} : Finset (Fin n)).filter (fun k => x k = true)) := by
      ext k; by_cases hk : k = i ∨ k = j <;> simp_all
    have hdisj : Disjoint ((Finset.univ \ {i, j}).filter (fun k => x k = true))
        (({i, j} : Finset (Fin n)).filter (fun k => x k = true)) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [Finset.mem_filter, Finset.mem_sdiff] at h1 h2
      exact h1.1.2 h2.1
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    have hpair : (({i, j} : Finset (Fin n)).filter (fun k => x k = true)).card = 0 ∨
        (({i, j} : Finset (Fin n)).filter (fun k => x k = true)).card = 2 := by
      cases hxi : x i
      · left; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k hk; rcases Finset.mem_insert.1 hk with h | h
        · subst h; simp [hxi]
        · rw [Finset.mem_singleton] at h; subst h; simp [← hx, hxi]
      · right
        rw [Finset.filter_true_of_mem, Finset.card_pair hij]
        intro k hk; rcases Finset.mem_insert.1 hk with h | h
        · subst h; exact hxi
        · rw [Finset.mem_singleton] at h; subst h; rw [← hx, hxi]
    rcases hpair with h | h <;> rw [h] <;> simp [Nat.even_add]
