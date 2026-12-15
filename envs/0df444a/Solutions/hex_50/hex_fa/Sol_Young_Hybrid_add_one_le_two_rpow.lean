-- Prove2me | solution 1 for Young.Hybrid.add_one_le_two_rpow
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:38:08.165844+00:00
-- url     : https://prove2.me/submissions/b37882ab-dae0-4d2e-b74e-9233cb8d5487

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Mathlib

/-!
# The divisor bound `τ(n) ≪_ε n^ε`

`card_divisors_le_rpow`: for every `ε > 0` there is `C` with `#n.divisors ≤ C n^ε` for all
`n ≥ 1`. The proof is the usual one: `τ(n) / n^ε = ∏_{p^a ∥ n} (a + 1) / p^{aε}`; a factor is at
most `1` when `p^ε ≥ 2`, and at most `c = 1 + 1/(ε log 2)` otherwise, and there are at most
`2^{1/ε} + 1` primes with `p^ε < 2`.
-/

open Finset Real

namespace Young.Hybrid











end Young.Hybrid



open Finset Real

/-- `a + 1 ≤ c · 2^{aε}` with `c = 1 + 1/(ε log 2)`. -/
theorem solution {ε : ℝ} (hε : 0 < ε) (a : ℕ) :
    (a : ℝ) + 1 ≤ (1 + 1 / (ε * log 2)) * (2 : ℝ) ^ ((a : ℝ) * ε) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hL : 0 < ε * log 2 := by positivity
  have h1 : 1 + (a : ℝ) * ε * log 2 ≤ (2 : ℝ) ^ ((a : ℝ) * ε) := by
    rw [rpow_def_of_pos (by norm_num)]
    have := add_one_le_exp (log 2 * ((a : ℝ) * ε))
    linarith [show log 2 * ((a : ℝ) * ε) = (a : ℝ) * ε * log 2 by ring]
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h2 : (a : ℝ) + 1 ≤ (1 + 1 / (ε * log 2)) * (1 + (a : ℝ) * ε * log 2) := by
    have e : (1 + 1 / (ε * log 2)) * (1 + (a : ℝ) * ε * log 2) =
        1 + a + (a : ℝ) * (ε * log 2) + 1 / (ε * log 2) := by
      field_simp; ring
    rw [e]
    have : 0 ≤ (a : ℝ) * (ε * log 2) := by positivity
    have : 0 ≤ 1 / (ε * log 2) := by positivity
    linarith
  exact h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
