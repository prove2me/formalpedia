-- Prove2me | solution 1 for WernerTwoCopy.lemma_6_3
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T15:23:43.572416+00:00
-- url     : https://prove2.me/submissions/69879656-a83c-45cf-b14d-7842413b7a05

import Mathlib

open Matrix
open scoped ComplexOrder

theorem solution (r : ℕ) (δ : Fin r → ℝ) :
    ((r : ℝ) * ∑ i, δ i ^ 2 - (∑ i, δ i) ^ 2 =
        ∑ i, ∑ j, if i < j then (δ i - δ j) ^ 2 else 0) ∧
    0 ≤ (r : ℝ) * ∑ i, δ i ^ 2 - (∑ i, δ i) ^ 2 ∧
    ((∀ i j, δ i = δ j) → (r : ℝ) * ∑ i, δ i ^ 2 - (∑ i, δ i) ^ 2 = 0) := by
  set T := ∑ i, ∑ j, (if i < j then (δ i - δ j) ^ 2 else 0) with hT
  have hT' : (∑ i, ∑ j, (if j < i then (δ i - δ j) ^ 2 else 0)) = T := by
    rw [hT, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hS : (∑ i : Fin r, ∑ j : Fin r, (δ i - δ j) ^ 2) = T + T := by
    nth_rewrite 2 [← hT']
    rw [hT, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · rw [if_pos h, if_neg (not_lt.mpr h.le)]; ring
    · subst h; simp
    · rw [if_neg (not_lt.mpr h.le), if_pos h]; ring
  have hS2 : (∑ i : Fin r, ∑ j : Fin r, (δ i - δ j) ^ 2) =
      2 * ((r : ℝ) * ∑ i, δ i ^ 2 - (∑ i, δ i) ^ 2) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have h1 : (r : ℝ) * ∑ i, δ i ^ 2 - (∑ i, δ i) ^ 2 = T := by linarith
  refine ⟨h1, ?_, ?_⟩
  · rw [h1]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      split_ifs <;> positivity
  · intro h
    rw [h1, hT]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by simp [h i j]
