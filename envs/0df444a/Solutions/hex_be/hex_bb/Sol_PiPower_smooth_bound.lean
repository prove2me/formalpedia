-- Prove2me | solution 1 for PiPower.smooth_bound
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T12:03:53.345096+00:00
-- url     : https://prove2.me/submissions/5cb17d06-b45f-4706-bca0-e391277583c5

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Theorems.hex_62.hex_16.Thm_PiNormality_RestrictedComparison_pi_power_denominator_lower_bound
import Theorems.hex_b2.hex_c5.Thm_PiNormality_SmoothDenominators_generated_lower_bound

open Filter
open scoped Topology BigOperators
open PiNormality PiPower
theorem solution (S : Finset ℕ) (hS : ∀ r ∈ S, 2 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, (∃ e : ℕ → ℕ, q = ∏ r ∈ S, r ^ e r) →
      ∀ p : ℤ, (q : ℝ) ^ (-(1 + ε)) < |Real.pi - (p : ℝ) / q| :=
  PiNormality.SmoothDenominators.generated_lower_bound
    PiNormality.RestrictedComparison.pi_power_denominator_lower_bound hS (by linarith)
