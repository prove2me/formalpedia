-- Prove2me | solution 1 for GaussianPoincare.rescaledDiff_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:17:13.894383+00:00
-- url     : https://prove2.me/submissions/5d77f89e-90d5-407c-ba22-ded2298be3f8

import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_f6.hex_66.Def_SLT_GaussianPoincare_LevyContinuity
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Theorems.hex_0c.hex_06.Thm_GaussianPoincare_rescaledDiff_eq_deriv_at_intermediate
import Theorems.hex_b3.hex_ed.Thm_TaylorBound_firstDerivBound_spec


set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology Complex
open scoped ENNReal Topology BoundedContinuousFunction
open GaussianPoincare
open EfronSteinApp RademacherApprox TaylorBound
namespace GaussianPoincare
theorem _root_.solution {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f)
    (n : ℕ) [NeZero n] (x : RademacherSpace n) :
    |rescaledDiff n f x| ≤ firstDerivBound f hf := by
  obtain ⟨ξ, _, heq⟩ := rescaledDiff_eq_deriv_at_intermediate hf n x
  rw [heq]
  exact firstDerivBound_spec hf ξ
end GaussianPoincare
