-- Prove2me | solution 1 for LefebvreLemmas.comb_sum_neg_one_pow_mul_sq_mul_choose_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:33:38.437801+00:00
-- url     : https://prove2.me/submissions/dd6e2109-b451-4924-8c64-464546d21ba9

import Mathlib

set_option autoImplicit false
theorem solution (n : ℕ) (hn : 3 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * k ^ 2 * n.choose k = 0 := by
  have step (t : ℕ) (f : ℕ → ℤ) : (∑ k ∈ Finset.range (t+2), (-1:ℤ)^k * k * f k * (t+1).choose k) = -((t:ℤ)+1) * ∑ k ∈ Finset.range (t+1), (-1:ℤ)^k * f (k+1) * t.choose k := by
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have h : ((t:ℤ)+1) * t.choose k = ((t+1).choose (k+1):ℤ) * ((k:ℤ)+1) := by exact_mod_cast Nat.add_one_mul_choose_eq t k
    push_cast
    rw [pow_succ]
    linear_combination -((-1:ℤ)^k * f (k+1)) * h.symm
  have h₁ (m : ℕ) (hm : 2 ≤ m) : (∑ k ∈ Finset.range (m+1), (-1:ℤ)^k * k * m.choose k) = 0 := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    have h := step t (fun _ => 1)
    simpa [Int.alternating_sum_range_choose_of_ne (show t ≠ 0 by omega)] using h
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have h := step t (fun k => (k:ℤ))
  have a (x y : ℤ) : x*y*y = x*y^2 := by ring
  simp only [a, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_mul, Finset.sum_add_distrib, h₁ t (by omega), Int.alternating_sum_range_choose_of_ne (show t ≠ 0 by omega), add_zero, mul_zero] at h
  exact h
