-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.cPerimeter_polyBody
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:34:10.451076+00:00
-- url     : https://prove2.me/submissions/432821da-0ea6-4d9e-bc34-56955fa1fe04

import Definitions.hex_7f.hex_ff.Def_HumanVerification_CauchyCrofton_PolygonHausdorff
import Definitions.hex_7f.hex_12.Def_HumanVerification_CauchyCrofton_CyclicSum
import Definitions.hex_0f.hex_cc.Def_HumanVerification_CauchyCrofton_PolygonCauchy
import Theorems.hex_ef.hex_46.Thm_HumanVerification_CauchyCrofton_integral_abs_inner_circleVec
import Theorems.hex_1c.hex_d6.Thm_HumanVerification_CauchyCrofton_sum_abs_inner_edge
import Theorems.hex_d0.hex_34.Thm_NRR_Geometry_ConvexBody_perimeter_def
import Theorems.hex_93.hex_a7.Thm_NRR_Geometry_continuous_circleVec
import Theorems.hex_3a.hex_41.Thm_NRR_Geometry_norm_circleVec
import Theorems.hex_68.hex_70.Thm_NRR_Geometry_planarPerimeter_def
attribute [local simp] NRR.Geometry.norm_circleVec


section
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
namespace HumanVerification.CauchyCrofton
variable {K : Body} {A : AngleSystem}
private theorem intervalIntegrable_abs_inner (e : Point2) :
    IntervalIntegrable (fun θ : ℝ => |(inner ℝ e (circleVec θ) : ℝ)|) volume 0 (2 * Real.pi) :=
  (((continuous_const.inner continuous_circleVec)).abs).intervalIntegrable _ _
end HumanVerification.CauchyCrofton
end
end

set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body} {A : AngleSystem}
namespace HumanVerification.CauchyCrofton
theorem _root_.solution (h0 : (0 : Point2) ∈ interior (K : Set Point2)) :
    cPerimeter (polyBody K A h0) = ENNReal.ofReal (edgeLengthSum K A) := by
  rw [cPerimeter, NRR.Geometry.ConvexBody.perimeter_def, NRR.Geometry.planarPerimeter_def]
  congr 1
  have hcv : ∀ θ : ℝ, circleVec θ ≠ 0 := by
    intro θ hcon
    have := norm_circleVec θ
    rw [hcon, norm_zero] at this
    norm_num at this
  have hw : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      NRR.Geometry.ConvexBody.widthFunction (polyBody K A h0) (circleVec θ)
        = (1 / 2 : ℝ) * ∑ j ∈ Finset.range A.m,
            |(inner ℝ (vtx K A ((j : ℤ) + 1) - vtx K A (j : ℤ)) (circleVec θ) : ℝ)| := by
    intro θ _
    rw [sum_abs_inner_edge h0 (hcv θ)]
    ring
  rw [intervalIntegral.integral_congr hw, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum
      (fun i _ => intervalIntegrable_abs_inner _)]
  have hterm : ∀ j ∈ Finset.range A.m,
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
          |(inner ℝ (vtx K A ((j : ℤ) + 1) - vtx K A (j : ℤ)) (circleVec θ) : ℝ)|)
        = 4 * dist (vtx K A (j : ℤ)) (vtx K A ((j : ℤ) + 1)) := by
    intro j _
    rw [integral_abs_inner_circleVec, dist_eq_norm, norm_sub_rev]
  rw [Finset.sum_congr rfl hterm, edgeLengthSum, ← Finset.mul_sum]
  ring
end HumanVerification.CauchyCrofton
