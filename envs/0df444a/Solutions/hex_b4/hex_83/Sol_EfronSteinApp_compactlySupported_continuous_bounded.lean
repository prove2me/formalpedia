-- Prove2me | solution 1 for EfronSteinApp.compactlySupported_continuous_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:13:05.804714+00:00
-- url     : https://prove2.me/submissions/667c79f8-ad6a-42e0-b579-5012b804900c

import Definitions.hex_13.hex_cd.Def_SLT_GaussianPoincare_RademacherApprox
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Normed.Group.Bounded
import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology
open EfronSteinApp
variable {Ω : Type*}
namespace EfronSteinApp
theorem _root_.solution {f : ℝ → ℝ}
    (hcont : Continuous f) (hsupp : HasCompactSupport f) :
    ∃ C : ℝ, ∀ x : ℝ, ‖f x‖ ≤ C :=
  hsupp.exists_bound_of_continuous hcont
end EfronSteinApp
