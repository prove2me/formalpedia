-- Prove2me | solution 1 for MindUpload.RewardSwitch.latestRewardBlockIsOptimal
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T21:07:02.680021+00:00
-- url     : https://prove2.me/submissions/c6f25f4b-0fc0-4657-9029-3a5c85015ac4

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

theorem solution (n : ℕ) (fast slow : ℝ)
    (hs : 0 < slow) (hfs : slow < fast) (hf : fast < 1) :
    let weight : ℕ → ℝ := fun j => fast * (1-fast)^j - slow * (1-slow)^j
    ∃ k : ℕ, k ≤ n ∧
      (∑ j ∈ Finset.range k, weight j) = (1-slow)^k - (1-fast)^k ∧
      ∀ T ⊆ Finset.range n, (∑ j ∈ T, weight j) ≤ (1-slow)^k - (1-fast)^k := by
  intro weight
  have closed : ∀ k, (∑ j ∈ Finset.range k, weight j) = (1-slow)^k - (1-fast)^k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [weight, pow_succ]; ring
  have mono : ∀ j, weight j ≤ 0 → weight (j+1) ≤ 0 := by
    intro j h
    simp only [weight] at h ⊢
    have a1 : 0 ≤ 1 - fast := by linarith
    have a2 : 0 ≤ slow * (1 - slow) ^ j := mul_nonneg hs.le (pow_nonneg (by linarith) _)
    have b1 := mul_le_mul_of_nonneg_right (show fast * (1-fast)^j ≤ slow * (1-slow)^j by linarith) a1
    have b2 := mul_le_mul_of_nonneg_left (show 1 - fast ≤ 1 - slow by linarith) a2
    rw [pow_succ, pow_succ]
    nlinarith
  have pos : ∀ n, 0 < weight n → ∀ j ≤ n, 0 < weight j := by
    intro n hn j hj
    by_contra hc
    push_neg at hc
    have : ∀ i, weight (j + i) ≤ 0 := by
      intro i
      induction i with
      | zero => simpa using hc
      | succ i ih => exact mono _ ih
    have := this (n - j)
    rw [Nat.add_sub_cancel' hj] at this
    linarith
  have key : ∀ n, ∃ k ≤ n, ∀ T ⊆ Finset.range n, (∑ j ∈ T, weight j) ≤ ∑ j ∈ Finset.range k, weight j := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, le_refl _, fun T hT => ?_⟩
      have : T = ∅ := Finset.subset_empty.mp (by simpa using hT)
      simp [this]
    | succ n ih =>
      obtain ⟨k, hk, hT⟩ := ih
      by_cases hw : weight n ≤ 0
      · refine ⟨k, by omega, fun T hTs => ?_⟩
        have hsub : T.erase n ⊆ Finset.range n := by
          intro x hx
          have hx1 := Finset.mem_erase.mp hx
          have := hTs hx1.2
          simp only [Finset.mem_range] at this ⊢
          omega
        by_cases hn : n ∈ T
        · rw [← Finset.add_sum_erase T _ hn]
          have := hT _ hsub
          linarith
        · rw [Finset.erase_eq_of_notMem hn] at hsub
          exact hT _ hsub
      · push_neg at hw
        refine ⟨n + 1, le_refl _, fun T hTs => ?_⟩
        apply Finset.sum_le_sum_of_subset_of_nonneg hTs
        intro j hj _
        have := pos n hw j (by simp at hj; omega)
        linarith
  obtain ⟨k, hk, hT⟩ := key n
  exact ⟨k, hk, closed k, fun T hTs => (closed k) ▸ hT T hTs⟩
