-- Prove2me | solution 2 for BroughanRH.primeCounting
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T21:26:18.453157+00:00
-- url     : https://prove2.me/submissions/116b44e5-ad1b-4141-a469-e77dd9d6e62a

import Mathlib
import Theorems.hex_f1.hex_ec.Thm_mathlib_riemannHypothesis
import Theorems.hex_7b.hex_ac.Thm_VonKoch_primeCounting_sub_logIntegral_of_riemannHypothesis

theorem solution :
    ∃ C : ℝ, ∀ x : ℝ, 3 ≤ x →
      |(Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t| ≤
        C * Real.sqrt x * Real.log x :=
  VonKoch.primeCounting_sub_logIntegral_of_riemannHypothesis mathlib_riemannHypothesis
