-- Prove2me | solution 7 for MasulloRH.trace_formula_rational
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T21:26:19.273655+00:00
-- url     : https://prove2.me/submissions/114d4e5d-add5-4770-adc9-86d58c5c37b4

import Mathlib
import Theorems.hex_f1.hex_ec.Thm_mathlib_riemannHypothesis
import Theorems.hex_fc.hex_9e.Thm_MasulloRH_trace_formula_rational_iff_RH

set_option autoImplicit false

open MeasureTheory Set
open scoped Topology
open MasulloRH

theorem solution (α : ℝ) (hα : 0 < α) (φ : ℝ → ℂ)
    (hφ : IsRationalTraceTest φ) :
    IntegrableOn (realTraceIntegrand φ) (Ioi 1) ∧
    Summable (primePowerTraceTerm φ) ∧
    Summable (zetaTraceTerm φ α) ∧
    (∫ t in Ioi (1 : ℝ), realTraceIntegrand φ t) +
      (∑' i : Nat.Primes × ℕ, primePowerTraceTerm φ i) =
      mellin φ (1 / 2) + mellin φ (-1 / 2) -
        ∑' ρ : ZetaZerosInTraceStrip α, zetaTraceTerm φ α ρ :=
  MasulloRH.trace_formula_rational_iff_RH.mpr mathlib_riemannHypothesis α hα φ hφ
