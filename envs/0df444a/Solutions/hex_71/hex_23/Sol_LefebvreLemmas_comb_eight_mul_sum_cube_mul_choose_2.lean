-- Prove2me | solution 2 for LefebvreLemmas.comb_eight_mul_sum_cube_mul_choose
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:38:51.257239+00:00
-- url     : https://prove2.me/submissions/d17ae255-f434-4837-9067-76d3229a1264

import Mathlib

set_option autoImplicit false

private lemma sq_sum (n : ℕ) :
    4 * ∑ k ∈ Finset.range (n + 1), k ^ 2 * n.choose k = n * (n + 1) * 2 ^ n := by
  cases n with
  | zero => simp
  | succ m =>
    have hterm : ∀ k ∈ Finset.range (m + 1),
        (k + 1) ^ 2 * (m + 1).choose (k + 1) = (m + 1) * (k * m.choose k) + (m + 1) * m.choose k := by
      intro k _
      have h := Nat.add_one_mul_choose_eq m k
      calc (k + 1) ^ 2 * (m + 1).choose (k + 1)
          = (k + 1) * ((m + 1).choose (k + 1) * (k + 1)) := by ring
        _ = (k + 1) * ((m + 1) * m.choose k) := by rw [h]
        _ = _ := by ring
    rw [Finset.sum_range_succ', Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Nat.sum_range_mul_choose, Nat.sum_range_choose]
    cases m with
    | zero => simp
    | succ p =>
      simp only [Nat.add_sub_cancel, zero_pow two_ne_zero, zero_mul, add_zero]
      ring

private lemma lin_sum (n : ℕ) : 2 * ∑ k ∈ Finset.range (n + 1), k * n.choose k = n * 2 ^ n := by
  rw [Nat.sum_range_mul_choose]
  cases n with
  | zero => simp
  | succ p => rw [Nat.add_sub_cancel, pow_succ]; ring

theorem solution (n : ℕ) :
    8 * ∑ k ∈ Finset.range (n + 1), k ^ 3 * n.choose k = n ^ 2 * (n + 3) * 2 ^ n := by
  cases n with
  | zero => simp
  | succ m =>
    have hterm : ∀ k ∈ Finset.range (m + 1), (k + 1) ^ 3 * (m + 1).choose (k + 1)
        = (m + 1) * (k ^ 2 * m.choose k) + 2 * ((m + 1) * (k * m.choose k)) + (m + 1) * m.choose k := by
      intro k _
      have h := Nat.add_one_mul_choose_eq m k
      calc (k + 1) ^ 3 * (m + 1).choose (k + 1)
          = (k + 1) ^ 2 * ((m + 1).choose (k + 1) * (k + 1)) := by ring
        _ = (k + 1) ^ 2 * ((m + 1) * m.choose k) := by rw [h]
        _ = _ := by ring
    rw [Finset.sum_range_succ', Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      Nat.sum_range_choose]
    simp only [zero_pow (by norm_num : (3 : ℕ) ≠ 0), zero_mul, add_zero]
    have h2 := sq_sum m
    have h1 := lin_sum m
    set S2 := ∑ k ∈ Finset.range (m + 1), k ^ 2 * m.choose k
    set S1 := ∑ k ∈ Finset.range (m + 1), k * m.choose k
    have h2' : 4 * (m * S2) = m * (m * (m + 1) * 2 ^ m) := by rw [← h2]; ring
    have h1' : 2 * (m * S1) = m * (m * 2 ^ m) := by rw [← h1]; ring
    rw [pow_succ]
    ring_nf
    ring_nf at h2 h1 h2' h1'
    linarith
