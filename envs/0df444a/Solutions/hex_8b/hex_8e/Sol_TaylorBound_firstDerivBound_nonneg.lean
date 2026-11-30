-- Prove2me | solution 1 for TaylorBound.firstDerivBound_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:02:11.746017+00:00
-- url     : https://prove2.me/submissions/27ff3aa1-03c5-4778-b4f4-289a040cd93d

import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function
open scoped ENNReal Topology
open TaylorBound
open EfronSteinApp RademacherApprox
variable (n : ℕ) [NeZero n]
namespace TaylorBound
theorem _root_.solution {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    0 ≤ firstDerivBound f hf :=
  (deriv_bounded_of_compactlySupported hf).choose_spec.1
end TaylorBound
