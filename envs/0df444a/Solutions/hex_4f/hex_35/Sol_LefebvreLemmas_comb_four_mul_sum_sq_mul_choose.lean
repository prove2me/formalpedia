-- Prove2me | solution 1 for LefebvreLemmas.comb_four_mul_sum_sq_mul_choose
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:29:35.095649+00:00
-- url     : https://prove2.me/submissions/e56fe710-a381-4480-aef6-e2492f7c187e

import Mathlib

set_option autoImplicit false
theorem solution (n : ℕ) :
    4 * ∑ k ∈ Finset.range (n + 1), k ^ 2 * n.choose k = n * (n + 1) * 2 ^ n := by
  have step (t : ℕ) (f : ℕ → ℕ) : (∑ k ∈ Finset.range (t+2), k * f k * (t+1).choose k) = (t+1) * ∑ k ∈ Finset.range (t+1), f (k+1) * t.choose k := by
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    calc
      _ = f (i+1) * ((t+1).choose (i+1) * (i+1)) := by ring
      _ = _ := by rw [← Nat.add_one_mul_choose_eq]; ring
  have h₁ (t : ℕ) : 2 * (∑ k ∈ Finset.range (t+1), k * t.choose k) = t * 2^t := by
    rw [Nat.sum_range_mul_choose]
    cases t with
    | zero => simp
    | succ t => simp [pow_succ] <;> ring
  have h₂ (t : ℕ) : 4 * (∑ k ∈ Finset.range (t+1), k^2 * t.choose k) = t*(t+1)*2^t := by
    cases t with
    | zero => simp
    | succ t =>
      have hs := step t (fun k => k)
      simp only [← sq, add_mul, one_mul, Finset.sum_add_distrib, Nat.sum_range_choose] at hs
      rw [hs, pow_succ]
      nlinarith only [congrArg (fun z : ℕ => 2*(t+1)*z) (h₁ t)]
  exact h₂ n
