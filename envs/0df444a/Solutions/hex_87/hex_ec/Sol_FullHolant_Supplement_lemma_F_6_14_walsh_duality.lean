-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_14_walsh_duality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:34:00.982854+00:00
-- url     : https://prove2.me/submissions/cd946071-eeb0-4aaf-812f-c638eff6dd61

import Mathlib

set_option autoImplicit false

theorem solution
    {n : ℕ} (g : (Fin n → Bool) → ℂ) :
    ((∀ y, g y ≠ 0 → Even (Finset.univ.filter (fun k => y k = true)).card) →
      ∀ x : Fin n → Bool,
        ∑ y, (-1 : ℂ) ^ (Finset.univ.filter (fun k => (!x k && y k) = true)).card * g y =
          ∑ y, (-1 : ℂ) ^ (Finset.univ.filter (fun k => (x k && y k) = true)).card * g y) ∧
    ((∀ y, g y ≠ 0 → ¬ Even (Finset.univ.filter (fun k => y k = true)).card) →
      ∀ x : Fin n → Bool,
        ∑ y, (-1 : ℂ) ^ (Finset.univ.filter (fun k => (!x k && y k) = true)).card * g y =
          -∑ y, (-1 : ℂ) ^ (Finset.univ.filter (fun k => (x k && y k) = true)).card * g y) := by
  have split : ∀ x y : Fin n → Bool,
      (Finset.univ.filter (fun k => (!x k && y k) = true)).card +
        (Finset.univ.filter (fun k => (x k && y k) = true)).card =
      (Finset.univ.filter (fun k => y k = true)).card := by
    intro x y
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases x k <;> cases y k <;> simp
    · rw [Finset.disjoint_left]; intro k h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      cases hx : x k <;> simp_all
  have term : ∀ x y : Fin n → Bool,
      (-1 : ℂ) ^ (Finset.univ.filter (fun k => (!x k && y k) = true)).card =
        (-1 : ℂ) ^ (Finset.univ.filter (fun k => y k = true)).card *
          (-1 : ℂ) ^ (Finset.univ.filter (fun k => (x k && y k) = true)).card := by
    intro x y
    rw [← split x y, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp
  refine ⟨?_, ?_⟩
  · intro hg x
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : g y = 0
    · simp [hy]
    · rw [term, (hg y hy).neg_one_pow, one_mul]
  · intro hg x
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : g y = 0
    · simp [hy]
    · rw [term, (Nat.not_even_iff_odd.1 (hg y hy)).neg_one_pow]; ring
