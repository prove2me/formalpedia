-- Prove2me | solution 4 for BroughanRH.chebyshev
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-28T17:47:51.515752+00:00
-- url     : https://prove2.me/submissions/0a37f4dc-a532-4e52-a645-083bca376465

import Mathlib
import Theorems.hex_f1.hex_ec.Thm_mathlib_riemannHypothesis
import Theorems.hex_8c.hex_d0.Thm_LandauCriterion_psi_error_of_riemannHypothesis

theorem solution :
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → |Chebyshev.psi x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 2 :=
  LandauCriterion.psi_error_of_riemannHypothesis mathlib_riemannHypothesis
