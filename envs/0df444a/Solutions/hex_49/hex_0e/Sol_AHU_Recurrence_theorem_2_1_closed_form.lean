-- Prove2me | solution 1 for AHU.Recurrence.theorem_2_1_closed_form
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:46:52.378601+00:00
-- url     : https://prove2.me/submissions/35254f16-de90-4911-83bc-f9433335ec14

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

theorem solution {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 1 < c)
    (T : ℝ → ℝ) (hT1 : T 1 = b)
    (hT : ∀ k : ℕ, T (c ^ (k + 1)) = a * T (c ^ (k + 1) / c) + b * c ^ (k + 1)) :
    ∀ k : ℕ, T (c ^ k) = b * c ^ k * ∑ i ∈ Finset.range (k + 1), (a / c) ^ i := by
  have hc0 : c ≠ 0 := ne_of_gt (lt_trans zero_lt_one hc)
  intro k
  induction k with
  | zero => simpa using hT1
  | succ k ih =>
    have hdiv : c ^ (k + 1) / c = c ^ k := by
      rw [pow_succ, mul_div_cancel_right₀ _ hc0]
    have hsum : (∑ i ∈ Finset.range (k + 2), (a / c) ^ i) =
        (∑ i ∈ Finset.range (k + 1), (a / c) ^ i) * (a / c) + 1 := by
      rw [Finset.sum_range_succ']
      simp only [pow_succ, pow_zero, Finset.sum_mul]
    rw [hT k, hdiv, ih, hsum]
    simp only [pow_succ]
    field_simp
