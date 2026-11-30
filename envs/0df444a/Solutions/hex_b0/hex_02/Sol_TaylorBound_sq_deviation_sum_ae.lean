-- Prove2me | solution 1 for TaylorBound.sq_deviation_sum_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:13:04.693429+00:00
-- url     : https://prove2.me/submissions/f345eddc-e79b-4533-b2b3-bab20c24eef9

import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Theorems.hex_09.hex_22.Thm_TaylorBound_sq_deviation_sum
import Theorems.hex_f2.hex_ba.Thm_EfronSteinApp_coord_values_ae


set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function
open scoped ENNReal Topology
open TaylorBound
open EfronSteinApp RademacherApprox
variable (n : ℕ) [NeZero n]
namespace TaylorBound
theorem _root_.solution :
    ∀ᵐ x ∂(rademacherProductMeasure n),
    (aPlusProd n 0 x - rademacherSumProd n x)^2 +
    (aMinusProd n 0 x - rademacherSumProd n x)^2 = 4 / n := by
  filter_upwards [coord_values_ae n 0] with x hx
  exact sq_deviation_sum n x hx
end TaylorBound
