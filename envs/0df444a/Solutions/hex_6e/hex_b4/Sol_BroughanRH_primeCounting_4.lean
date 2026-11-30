-- Prove2me | solution 4 for BroughanRH.primeCounting
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-28T17:47:50.450253+00:00
-- url     : https://prove2.me/submissions/5eff6dec-934e-4bee-9e4a-4729266e0678

import Mathlib
import Theorems.hex_f1.hex_ec.Thm_mathlib_riemannHypothesis
import Theorems.hex_7b.hex_ac.Thm_VonKoch_primeCounting_sub_logIntegral_of_riemannHypothesis

theorem solution :
    ∃ C : ℝ, ∀ x : ℝ, 3 ≤ x →
      |(Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t| ≤
        C * Real.sqrt x * Real.log x :=
  VonKoch.primeCounting_sub_logIntegral_of_riemannHypothesis mathlib_riemannHypothesis
