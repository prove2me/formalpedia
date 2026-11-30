-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_12_arity_descent
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:00:15.307828+00:00
-- url     : https://prove2.me/submissions/32c6d8ac-83a6-4317-8dce-2027badbd849

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

theorem solution :
    (∀ (a : ℕ → ℕ) (L : ℕ), (∀ k < L, a (k + 1) + 2 ≤ a k) → 2 * L ≤ a 0) ∧
    (∀ (N : ℕ → ℕ) (b : ℕ), (∀ k, N (k + 1) ≤ b * N k) → ∀ k, N k ≤ N 0 * b ^ k) ∧
    (∀ (N : ℕ → ℕ) (b D : ℕ), (∀ k, N (k + 1) ≤ b * N k) → (∀ k, D < k → N k = 0) →
      ∀ K, ∑ k ∈ Finset.range K, N k ≤ N 0 * ∑ k ∈ Finset.range (D + 1), b ^ k) := by
  have geo : ∀ (N : ℕ → ℕ) (b : ℕ), (∀ k, N (k + 1) ≤ b * N k) → ∀ k, N k ≤ N 0 * b ^ k := by
    intro N b h k
    induction k with
    | zero => simp
    | succ k ih =>
      calc N (k + 1) ≤ b * N k := h k
        _ ≤ b * (N 0 * b ^ k) := Nat.mul_le_mul_left b ih
        _ = N 0 * b ^ (k + 1) := by ring
  refine ⟨?_, geo, ?_⟩
  · intro a L h
    have key : ∀ m ≤ L, a m + 2 * m ≤ a 0 := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have := h m (by omega)
        have := ih (by omega)
        omega
    have := key L le_rfl
    omega
  · intro N b D h hz K
    have step : ∀ K, ∑ k ∈ Finset.range K, N k ≤ ∑ k ∈ Finset.range (D + 1), N k := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ]
        by_cases hK : D < K
        · rw [hz K hK, add_zero]; exact ih
        · have hsub : Finset.range (K + 1) ⊆ Finset.range (D + 1) := by
            intro x hx; simp at hx ⊢; omega
          rw [← Finset.sum_range_succ]
          exact Finset.sum_le_sum_of_subset hsub
    calc ∑ k ∈ Finset.range K, N k ≤ ∑ k ∈ Finset.range (D + 1), N k := step K
      _ ≤ ∑ k ∈ Finset.range (D + 1), N 0 * b ^ k := Finset.sum_le_sum (fun k _ => geo N b h k)
      _ = N 0 * ∑ k ∈ Finset.range (D + 1), b ^ k := by rw [Finset.mul_sum]
