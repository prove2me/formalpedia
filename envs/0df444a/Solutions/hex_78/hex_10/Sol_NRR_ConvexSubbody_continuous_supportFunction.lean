-- Prove2me | solution 1 for NRR.ConvexSubbody.continuous_supportFunction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:53:40.615248+00:00
-- url     : https://prove2.me/submissions/64bb1c28-b3c0-41f9-96d7-be6e667b2a0a

import Mathlib
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_83.hex_7c.Def_NRR_BodySpace_SupportWidthContinuity
import Theorems.hex_7c.hex_42.Thm_NRR_ConvexSubbody_widthFunction_def
import Theorems.hex_07.hex_a5.Thm_NRR_ConvexSubbody_continuous_supportFunction_dir
import Theorems.hex_6b.hex_6b.Thm_NRR_ConvexSubbody_abs_supportFunction_sub_le_hausdorffDist_mul_norm
import Theorems.hex_7f.hex_15.Thm_NRR_BodySpace_toGeometryConvexBody_area
import Theorems.hex_f3.hex_40.Thm_NRR_BodySpace_toGeometryConvexBody_carrier
import Theorems.hex_63.hex_47.Thm_NRR_ConvexSubbody_body_carrier
import Theorems.hex_8c.hex_c7.Thm_NRR_ConvexSubbody_coe_to_set
import Theorems.hex_48.hex_54.Thm_NRR_ConvexSubbody_dist_eq_hausdorffDist
import Theorems.hex_11.hex_36.Thm_NRR_ConvexSubbody_toNonemptyCompacts_carrier
import Theorems.hex_61.hex_20.Thm_NRR_Geometry_ConvexBody_abs_supportFunction_sub_le_hausdorffDist_mul_norm
import Theorems.hex_dc.hex_9b.Thm_NRR_Geometry_ConvexBody_closure_eq
import Theorems.hex_98.hex_db.Thm_NRR_Geometry_ConvexBody_coe_interHalfspace
import Theorems.hex_cd.hex_d2.Thm_NRR_Geometry_ConvexBody_coe_mk
import Theorems.hex_0d.hex_27.Thm_NRR_Geometry_ConvexBody_cutLowerClosed_carrier
import Theorems.hex_04.hex_89.Thm_NRR_Geometry_ConvexBody_cutUpperClosed_carrier
import Theorems.hex_4c.hex_6a.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_carrier
import Theorems.hex_9f.hex_19.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_id
import Theorems.hex_64.hex_64.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_symm
import Theorems.hex_ba.hex_60.Thm_NRR_Geometry_ConvexBody_imageLinearIsometryEquiv_carrier
import Theorems.hex_aa.hex_2e.Thm_NRR_Geometry_ConvexBody_mem_carrier
import Theorems.hex_81.hex_90.Thm_NRR_Geometry_ConvexBody_mem_coe
import Theorems.hex_bb.hex_b1.Thm_NRR_Geometry_ConvexBody_mem_cutLowerClosed
import Theorems.hex_3a.hex_33.Thm_NRR_Geometry_ConvexBody_mem_cutUpperClosed
import Theorems.hex_e9.hex_a3.Thm_NRR_Geometry_ConvexBody_mem_imageLinearEquiv
import Theorems.hex_1e.hex_b5.Thm_NRR_Geometry_ConvexBody_mem_imageLinearIsometryEquiv
import Theorems.hex_3d.hex_04.Thm_NRR_Geometry_ConvexBody_mem_neg
import Theorems.hex_24.hex_54.Thm_NRR_Geometry_ConvexBody_mem_preimageLinearEquiv
import Theorems.hex_7e.hex_74.Thm_NRR_Geometry_ConvexBody_mem_scalePos
import Theorems.hex_20.hex_c2.Thm_NRR_Geometry_ConvexBody_neg_carrier
import Theorems.hex_54.hex_ae.Thm_NRR_Geometry_ConvexBody_preimageLinearEquiv_carrier
import Theorems.hex_d1.hex_97.Thm_NRR_Geometry_ConvexBody_scalePos_carrier
import Theorems.hex_58.hex_c1.Thm_NRR_Geometry_ConvexBody_scalePos_one
import Theorems.hex_3f.hex_99.Thm_NRR_Geometry_ConvexBody_supportFunction_neg_body
import Theorems.hex_c7.hex_0b.Thm_NRR_Geometry_ConvexBody_supportFunction_scalePos
import Theorems.hex_b9.hex_cb.Thm_NRR_Geometry_ConvexBody_supportFunction_smul_direction_of_nonneg
import Theorems.hex_60.hex_88.Thm_NRR_Geometry_ConvexBody_supportFunction_translate
import Theorems.hex_61.hex_b9.Thm_NRR_Geometry_ConvexBody_supportFunction_zero_direction
import Theorems.hex_e9.hex_5c.Thm_NRR_Geometry_ConvexBody_toMathlib_carrier
import Theorems.hex_a3.hex_85.Thm_NRR_Geometry_ConvexBody_widthFunction_def
import Theorems.hex_64.hex_2c.Thm_NRR_Geometry_ConvexBody_widthFunction_neg
import Theorems.hex_cc.hex_35.Thm_NRR_Geometry_ConvexBody_widthFunction_scalePos_body
import Theorems.hex_44.hex_25.Thm_NRR_Geometry_ConvexBody_widthFunction_translate
import Theorems.hex_49.hex_5e.Thm_NRR_Geometry_ConvexBody_widthFunction_zero
import Theorems.hex_95.hex_d4.Thm_NRR_Geometry_circleVec_one_coord
import Theorems.hex_4f.hex_5c.Thm_NRR_Geometry_circleVec_zero_coord
import Theorems.hex_3a.hex_41.Thm_NRR_Geometry_norm_circleVec
import Theorems.hex_99.hex_83.Thm_NRR_Halfspace_mem_halfspace
import Theorems.hex_6a.hex_fc.Thm_NRR_Halfspace_of_eq_lowerClosedHalfspace
import Theorems.hex_a8.hex_8f.Thm_NRR_SolidConvexBody_coe_ofConvexBody
attribute [local simp] NRR.BodySpace.toGeometryConvexBody_area
attribute [local simp] NRR.BodySpace.toGeometryConvexBody_carrier
attribute [local simp] NRR.ConvexSubbody.body_carrier
attribute [local simp] NRR.ConvexSubbody.coe_to_set
attribute [local simp] NRR.ConvexSubbody.toNonemptyCompacts_carrier
attribute [local simp] NRR.Geometry.ConvexBody.closure_eq
attribute [local simp] NRR.Geometry.ConvexBody.coe_interHalfspace
attribute [local simp] NRR.Geometry.ConvexBody.coe_mk
attribute [local simp] NRR.Geometry.ConvexBody.cutLowerClosed_carrier
attribute [local simp] NRR.Geometry.ConvexBody.cutUpperClosed_carrier
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_id
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_symm
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearIsometryEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_coe
attribute [local simp] NRR.Geometry.ConvexBody.mem_cutLowerClosed
attribute [local simp] NRR.Geometry.ConvexBody.mem_cutUpperClosed
attribute [local simp] NRR.Geometry.ConvexBody.mem_imageLinearEquiv
attribute [local simp] NRR.Geometry.ConvexBody.mem_imageLinearIsometryEquiv
attribute [local simp] NRR.Geometry.ConvexBody.mem_neg
attribute [local simp] NRR.Geometry.ConvexBody.mem_preimageLinearEquiv
attribute [local simp] NRR.Geometry.ConvexBody.mem_scalePos
attribute [local simp] NRR.Geometry.ConvexBody.neg_carrier
attribute [local simp] NRR.Geometry.ConvexBody.preimageLinearEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.scalePos_carrier
attribute [local simp] NRR.Geometry.ConvexBody.scalePos_one
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_neg_body
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_scalePos
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_smul_direction_of_nonneg
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_translate
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_zero_direction
attribute [local simp] NRR.Geometry.ConvexBody.toMathlib_carrier
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_def
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_neg
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_scalePos_body
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_translate
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_zero
attribute [local simp] NRR.Geometry.circleVec_one_coord
attribute [local simp] NRR.Geometry.circleVec_zero_coord
attribute [local simp] NRR.Geometry.norm_circleVec
attribute [local simp] NRR.Halfspace.mem_halfspace
attribute [local simp] NRR.Halfspace.of_eq_lowerClosedHalfspace
attribute [local simp] NRR.SolidConvexBody.coe_ofConvexBody


attribute [local simp] NRR.ConvexSubbody.widthFunction_def

set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
namespace NRR.ConvexSubbody
theorem _root_.solution :
    Continuous fun z : ConvexSubbody K × Plane => z.1.supportFunction z.2 := by
  refine continuous_iff_continuousAt.mpr ?_
  intro p
  refine Metric.tendsto_nhds.mpr ?_
  intro ε εpos
  have hbound : ∀ᶠ x : ConvexSubbody K × Plane in 𝓝 p,
      |x.1.supportFunction x.2 - p.1.supportFunction x.2| ≤
        Metric.hausdorffDist (x.1.body : Set Plane) (p.1.body : Set Plane) * ‖x.2‖ :=
    Filter.Eventually.of_forall fun x =>
      abs_supportFunction_sub_le_hausdorffDist_mul_norm x.1 p.1 x.2
  have htend : Tendsto (fun x : ConvexSubbody K × Plane =>
      Metric.hausdorffDist (x.1.body : Set Plane) (p.1.body : Set Plane) * ‖x.2‖) (𝓝 p) (𝓝 0) := by
    have hc : Continuous fun C : ConvexSubbody K =>
        Metric.hausdorffDist (C.body : Set Plane) (p.1.body : Set Plane) := by
      have hEq : (fun C : ConvexSubbody K =>
            Metric.hausdorffDist (C.body : Set Plane) (p.1.body : Set Plane))
          = fun C : ConvexSubbody K => dist C p.1 := by
        funext C; rw [dist_eq_hausdorffDist]
      rw [hEq]; exact continuous_id.dist continuous_const
    have h1 : Continuous (fun x : ConvexSubbody K × Plane =>
        Metric.hausdorffDist (x.1.body : Set Plane) (p.1.body : Set Plane) * ‖x.2‖) :=
      (hc.comp continuous_fst).mul (continuous_norm.comp continuous_snd)
    have h2 := h1.tendsto p
    have h3 : Metric.hausdorffDist (p.1.body : Set Plane) (p.1.body : Set Plane) * ‖p.2‖ = (0 : ℝ) := by
      simp [Metric.hausdorffDist_self_zero]
    exact h3 ▸ h2
  have hdir : Tendsto (fun x : ConvexSubbody K × Plane =>
      p.1.supportFunction x.2 - p.1.supportFunction p.2) (𝓝 p) (𝓝 0) := by
    have h := ((continuous_supportFunction_dir p.1).comp continuous_snd).tendsto p
    have h2 : Tendsto (fun x : ConvexSubbody K × Plane =>
        p.1.supportFunction x.2 - p.1.supportFunction p.2) (𝓝 p)
        (𝓝 (p.1.supportFunction p.2 - p.1.supportFunction p.2)) :=
      h.sub tendsto_const_nhds
    simpa using h2
  filter_upwards [hbound,
    htend.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by linarith)),
    hdir.eventually (Metric.ball_mem_nhds _ (half_pos εpos))] with x hx₁ hx₂ hx₃
  rw [Real.dist_eq, abs_lt]
  rw [Real.dist_eq, abs_lt, sub_zero] at hx₃
  have hb := abs_le.mp hx₁
  constructor <;> nlinarith [hb.1, hb.2, hx₂, hx₃.1, hx₃.2]
end NRR.ConvexSubbody
