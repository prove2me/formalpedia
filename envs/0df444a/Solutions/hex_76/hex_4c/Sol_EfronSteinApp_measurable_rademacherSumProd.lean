-- Prove2me | solution 1 for EfronSteinApp.measurable_rademacherSumProd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:00:38.968268+00:00
-- url     : https://prove2.me/submissions/8ddecbfc-9d1d-489c-a9dc-3ddc836364ff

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
open RademacherApprox
variable (n : ℕ)
namespace EfronSteinApp
theorem _root_.solution : Measurable (rademacherSumProd n) := by
  unfold rademacherSumProd
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro i _
  exact measurable_pi_apply i
end EfronSteinApp
