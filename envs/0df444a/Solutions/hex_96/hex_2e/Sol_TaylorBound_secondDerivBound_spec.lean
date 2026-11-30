-- Prove2me | solution 1 for TaylorBound.secondDerivBound_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:05:31.919957+00:00
-- url     : https://prove2.me/submissions/e75b11ff-331b-4de2-8eb0-b26d46c5b9cc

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
    |deriv (deriv f) x| ≤ secondDerivBound f hf :=
  (deriv2_bounded_of_compactlySupported hf).choose_spec.2 x
end TaylorBound
