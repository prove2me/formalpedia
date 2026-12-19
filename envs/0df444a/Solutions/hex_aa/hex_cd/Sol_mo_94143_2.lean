-- Prove2me | solution 2 for mo_94143
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-18T13:55:38.143481+00:00
-- url     : https://prove2.me/submissions/c2565ed3-e296-4b01-b962-0b85a9abde71

import Mathlib

/-!
# The s = 1 case of the infinite sum of products
The question considers, for a fixed integer `s`, the sum
`∑_{k ≥ 0} ∏_{l=1}^k [1 - (1 - 2^{-l})^s]`, and states that for `s = 1` this is the
series `∑ 2^{-k(k+1)/2}`. This file formalizes exactly that stated special case
`s = 1`: for every `k` the `k`-th term (the product over `l = 1..k`) equals
`2^{-k(k+1)/2}`, and the series is summable. It does not address lower bounds or
other values of `s`.

Source: https://mathoverflow.net/questions/94143

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

private lemma p94143 (k : ℕ) : ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ)) =
    ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih]
    have e : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
      have h : (k + 1) * (k + 1 + 1) = k * (k + 1) + (k + 1) * 2 := by ring
      rw [h, Nat.add_mul_div_right _ _ (by norm_num)]
    rw [e, pow_add]
    ring

theorem solution : (∀ k : ℕ, ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ)) = ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2)) ∧
    Summable (fun k : ℕ => ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ))) := by
  refine ⟨p94143, ?_⟩
  have hf : (fun k : ℕ => ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ))) =
      fun k : ℕ => ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2) := funext p94143
  rw [hf]
  have hg : Summable fun k : ℕ => ((2 : ℝ)⁻¹) ^ k :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hg
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  rcases k with _ | k
  · simp
  · rw [Nat.le_div_iff_mul_le (by norm_num)]
    nlinarith
