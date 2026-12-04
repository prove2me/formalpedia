-- Prove2me | solution 1 for LefebvreLemmas.comb_sum_choose_add_div_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:38:18.082915+00:00
-- url     : https://prove2.me/submissions/a1ea4477-7f77-483a-abb3-feacb1fba52d

import Mathlib

set_option autoImplicit false

private lemma step (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1 + 1), ((n + 1 + k).choose k : ℚ) / 2 ^ k
      = 2 * ∑ k ∈ Finset.range (n + 1), ((n + k).choose k : ℚ) / 2 ^ k := by
  -- Pascal's rule on every term of index j + 1
  have hpas : ∀ j : ℕ, ((n + 1 + (j + 1)).choose (j + 1) : ℚ) / 2 ^ (j + 1)
      = ((n + 1 + j).choose j : ℚ) / 2 ^ j / 2 + ((n + (j + 1)).choose (j + 1) : ℚ) / 2 ^ (j + 1) := by
    intro j
    have h : (n + 1 + (j + 1)).choose (j + 1) = (n + 1 + j).choose j + (n + (j + 1)).choose (j + 1) := by
      rw [show n + 1 + (j + 1) = (n + 1 + j) + 1 by ring, Nat.choose_succ_succ,
        show n + 1 + j = n + (j + 1) by ring]
    rw [h, Nat.cast_add, pow_succ]
    ring
  have e1 := Finset.sum_range_succ' (fun k => ((n + 1 + k).choose k : ℚ) / 2 ^ k) (n + 1)
  have e2 := Finset.sum_range_succ (fun k => ((n + 1 + k).choose k : ℚ) / 2 ^ k) (n + 1)
  have e3 := Finset.sum_range_succ' (fun k => ((n + k).choose k : ℚ) / 2 ^ k) (n + 1)
  have e4 := Finset.sum_range_succ (fun k => ((n + k).choose k : ℚ) / 2 ^ k) (n + 1)
  have e5 : ∑ j ∈ Finset.range (n + 1), ((n + 1 + (j + 1)).choose (j + 1) : ℚ) / 2 ^ (j + 1)
      = (∑ j ∈ Finset.range (n + 1), ((n + 1 + j).choose j : ℚ) / 2 ^ j) / 2
        + ∑ j ∈ Finset.range (n + 1), ((n + (j + 1)).choose (j + 1) : ℚ) / 2 ^ (j + 1) := by
    rw [Finset.sum_congr rfl (fun j _ => hpas j), Finset.sum_add_distrib, Finset.sum_div]
  simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, div_one] at e1 e2 e3 e4
  -- central term: C(2n+2, n+1) = 2 C(2n+1, n+1)
  have hD : ((n + 1 + (n + 1)).choose (n + 1) : ℚ) = 2 * ((n + (n + 1)).choose (n + 1) : ℚ) := by
    have h : (n + 1 + (n + 1)).choose (n + 1) = 2 * (n + (n + 1)).choose (n + 1) := by
      rw [show n + 1 + (n + 1) = (n + (n + 1)) + 1 by ring, Nat.choose_succ_succ,
        show n + (n + 1) = 2 * n + 1 by ring,
        Nat.choose_symm_of_eq_add (show 2 * n + 1 = n + (n + 1) by ring)]
      ring
    exact_mod_cast h
  have hD' : ((n + 1 + (n + 1)).choose (n + 1) : ℚ) / 2 ^ (n + 1)
      = 2 * (((n + (n + 1)).choose (n + 1) : ℚ) / 2 ^ (n + 1)) := by
    rw [hD]; ring
  linarith

theorem solution (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ((n + k).choose k : ℚ) / 2 ^ k = 2 ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [step m, ih, pow_succ]
    ring
