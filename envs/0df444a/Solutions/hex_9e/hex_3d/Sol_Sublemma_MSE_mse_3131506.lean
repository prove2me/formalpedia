-- Prove2me | solution 1 for Sublemma.MSE.mse_3131506
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:53:19.440002+00:00
-- url     : https://prove2.me/submissions/6212b871-20d7-4c41-a511-feb5adcaffb8

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

set_option autoImplicit false

theorem solution : (∀ n a b : ℕ, a.Prime → b.Prime → a+b = 2*n →
      ∃ p : ℕ, p.Prime ∧ n ≤ p ∧ p ≤ 2*n-2 ∧ (¬ n.Prime → n < p)) ∧
    (∀ n p q r : ℕ, 0 < n → n^2 ≤ p → p < (n+1)^2 →
      (n+1)^2 < r → r < (n+2)^2 → r.Prime →
      (∀ s : ℕ, p < s → s < q → ¬ s.Prime) →
      q*n^2 < p*(n+2)^2) := by
  constructor
  · intro n a b ha hb hab
    have ha2 : 2 ≤ a := ha.two_le
    have hb2 : 2 ≤ b := hb.two_le
    rcases le_total a b with hle | hle
    · refine ⟨b, hb, by omega, by omega, fun hnp => ?_⟩
      by_contra h
      have hbn : b = n := by omega
      exact hnp (hbn ▸ hb)
    · refine ⟨a, ha, by omega, by omega, fun hnp => ?_⟩
      by_contra h
      have han : a = n := by omega
      exact hnp (han ▸ ha)
  · intro n p q r hn hp1 hp2 hr1 hr2 hrp hgap
    have hqr : q ≤ r := by
      by_contra h
      push Not at h
      exact hgap r (by omega) h hrp
    have hqn : q < (n + 2) ^ 2 := by omega
    have h1 : q * n ^ 2 < (n + 2) ^ 2 * n ^ 2 :=
      Nat.mul_lt_mul_of_pos_right hqn (by positivity)
    have h2 : (n + 2) ^ 2 * n ^ 2 ≤ (n + 2) ^ 2 * p :=
      Nat.mul_le_mul_left _ hp1
    linarith
