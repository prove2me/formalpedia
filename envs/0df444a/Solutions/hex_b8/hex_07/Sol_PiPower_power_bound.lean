-- Prove2me | solution 1 for PiPower.power_bound
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T12:03:54.621503+00:00
-- url     : https://prove2.me/submissions/f99845a5-a1df-441c-960a-f412b3cfb11a

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Theorems.hex_62.hex_16.Thm_PiNormality_RestrictedComparison_pi_power_denominator_lower_bound

open Filter
open scoped Topology BigOperators
open PiNormality PiPower
theorem solution (b : ℕ) (hb : 2 ≤ b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℤ,
      ((b ^ n : ℕ) : ℝ) ^ (-(1 + ε)) < |Real.pi - (p : ℝ) / (b ^ n : ℕ)| :=
  PiNormality.RestrictedComparison.pi_power_denominator_lower_bound b hb (1 + ε) (by linarith)
