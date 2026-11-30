-- Prove2me | solution 1 for TaylorBound.firstDerivBound_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:02:14.554156+00:00
-- url     : https://prove2.me/submissions/ea1d9f6f-1389-4a68-85fb-cfb711a08da8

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
theorem _root_.solution {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) (x : ℝ) :
    |deriv f x| ≤ firstDerivBound f hf :=
  (deriv_bounded_of_compactlySupported hf).choose_spec.2 x
end TaylorBound
