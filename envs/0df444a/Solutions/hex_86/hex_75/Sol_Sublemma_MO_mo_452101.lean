-- Prove2me | solution 1 for Sublemma.MO.mo_452101
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:57:16.27309+00:00
-- url     : https://prove2.me/submissions/d4fd7a18-1359-48d3-ac03-246a89325ec7

import Mathlib

set_option autoImplicit false

/-!
# Convergence of `∑ 1/(x^i - y^i)` for `|x|, |y| > 1`, `|x| ≠ |y|`

Let `a` be the one of larger norm and `b` the other. Then
`‖a^(i+1) - b^(i+1)‖ ≥ ‖a‖^(i+1) - ‖b‖^(i+1) ≥ (‖a‖ - ‖b‖) ‖a‖^i`, so the terms are bounded by a
geometric series of ratio `1/‖a‖ < 1`.
-/

namespace OMA.B452101

theorem key (a b : ℂ) (hab : ‖b‖ < ‖a‖) (i : ℕ) :
    ‖1 / (a ^ (i + 1) - b ^ (i + 1))‖ ≤ (1 / (‖a‖ - ‖b‖)) * (1 / ‖a‖) ^ i := by
  have hδ : 0 < ‖a‖ - ‖b‖ := by linarith
  have ha0 : 0 < ‖a‖ := lt_of_le_of_lt (norm_nonneg b) hab
  have h1 : ‖a ^ (i + 1)‖ - ‖b ^ (i + 1)‖ ≤ ‖a ^ (i + 1) - b ^ (i + 1)‖ := norm_sub_norm_le _ _
  rw [norm_pow, norm_pow, pow_succ, pow_succ] at h1
  have h2 : ‖b‖ ^ i ≤ ‖a‖ ^ i := pow_le_pow_left₀ (norm_nonneg b) hab.le i
  have h3 : ‖b‖ ^ i * ‖b‖ ≤ ‖a‖ ^ i * ‖b‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg b)
  have hL : (‖a‖ - ‖b‖) * ‖a‖ ^ i ≤ ‖a ^ (i + 1) - b ^ (i + 1)‖ := by nlinarith
  have hLpos : 0 < (‖a‖ - ‖b‖) * ‖a‖ ^ i := mul_pos hδ (pow_pos ha0 i)
  rw [norm_div, norm_one]
  calc 1 / ‖a ^ (i + 1) - b ^ (i + 1)‖ ≤ 1 / ((‖a‖ - ‖b‖) * ‖a‖ ^ i) :=
        one_div_le_one_div_of_le hLpos hL
    _ = (1 / (‖a‖ - ‖b‖)) * (1 / ‖a‖) ^ i := by
        rw [one_div_pow, one_div_mul_one_div]

theorem summ (a b : ℂ) (ha : 1 < ‖a‖) (hab : ‖b‖ < ‖a‖) :
    Summable (fun i : ℕ => ‖1 / (a ^ (i + 1) - b ^ (i + 1))‖) := by
  have ha0 : 0 < ‖a‖ := by linarith
  have hr0 : 0 ≤ 1 / ‖a‖ := by positivity
  have hr1 : 1 / ‖a‖ < 1 := by
    rw [div_lt_one ha0]
    exact ha
  have hg : Summable (fun i : ℕ => (1 / (‖a‖ - ‖b‖)) * (1 / ‖a‖) ^ i) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  exact Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => key a b hab i) hg

end OMA.B452101

open OMA.B452101 in
theorem solution : ∀ x y : ℂ, 1 < ‖x‖ → 1 < ‖y‖ → ‖x‖ ≠ ‖y‖ →
    Summable (fun i : ℕ => 1 / (x ^ (i + 1) - y ^ (i + 1))) ∧
    Summable (fun i : ℕ => ‖1 / (x ^ (i + 1) - y ^ (i + 1))‖) := by
  intro x y hx hy hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hN' := summ y x hy h
    have e : (fun i : ℕ => ‖1 / (x ^ (i + 1) - y ^ (i + 1))‖) =
        fun i : ℕ => ‖1 / (y ^ (i + 1) - x ^ (i + 1))‖ := by
      funext i
      rw [norm_div, norm_div, norm_sub_rev]
    have hN : Summable (fun i : ℕ => ‖1 / (x ^ (i + 1) - y ^ (i + 1))‖) := by
      rw [e]
      exact hN'
    exact ⟨hN.of_norm, hN⟩
  · have hN := summ x y hx h
    exact ⟨hN.of_norm, hN⟩
