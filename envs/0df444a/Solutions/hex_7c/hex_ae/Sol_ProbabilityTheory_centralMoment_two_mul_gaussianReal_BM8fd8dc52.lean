-- Prove2me | solution 1 for ProbabilityTheory.centralMoment_two_mul_gaussianReal_BM8fd8dc52
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:30:54.210893+00:00
-- url     : https://prove2.me/submissions/6f05011d-83ae-4764-a61c-6e4c25db2849

import Definitions.hex_ee.hex_66.Def_SourceProof_76a6083be786724fac218630_BM8fd8dc52
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Distributions.Gaussian.Real



open MeasureTheory
open scoped NNReal

open ProbabilityTheory

theorem solution (μ : ℝ) (σ : ℝ≥0) (n : ℕ) :
    centralMoment id (2 * n) (gaussianReal μ (σ^2))
    = σ ^ (2 * n) * Nat.doubleFactorial (2 * n - 1) := by
  first
  | exact Prove2MeSourceProof.h_76a6083be786724fac218630
  | apply Prove2MeSourceProof.h_76a6083be786724fac218630 <;> assumption
