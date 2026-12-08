-- Prove2me | solution 2 for EfronSteinApp.measurable_rademacherSumProd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:07:14.979481+00:00
-- url     : https://prove2.me/submissions/75ca5c80-646b-4390-9a0b-d4e7382d4864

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
theorem solution : Measurable (rademacherSumProd n) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold rademacherSumProd; first | fun_prop | continuity | measurability | simp_all | aesop)
