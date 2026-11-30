-- Prove2me | solution 1 for ProbabilityTheory.centralMoment_fun_two_mul_gaussianReal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:30:54.321053+00:00
-- url     : https://prove2.me/submissions/36e29661-fb63-45f3-8705-0d866ba6d5e6

import Definitions.hex_1a.hex_ae.Def_SourceProof_75de1a4ad84998f16dc51f8a
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Distributions.Gaussian.Real



open MeasureTheory
open scoped NNReal

open ProbabilityTheory

theorem solution (μ : ℝ) (σ : ℝ≥0) (n : ℕ) :
    centralMoment (fun x ↦ x) (2 * n) (gaussianReal μ (σ^2))
    = σ ^ (2 * n) * Nat.doubleFactorial (2 * n - 1) := by
  first
  | exact Prove2MeSourceProof.h_75de1a4ad84998f16dc51f8a
  | apply Prove2MeSourceProof.h_75de1a4ad84998f16dc51f8a <;> assumption
