-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.hausdorffPerimeter_eq_cauchyPerimeter_of_zero_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:39:08.022282+00:00
-- url     : https://prove2.me/submissions/9d606b57-12f2-4ceb-80ac-0d05645d7523

import Definitions.hex_0f.hex_cc.Def_HumanVerification_CauchyCrofton_PolygonCauchy
import Definitions.hex_a5.hex_31.Def_HumanVerification_CauchyCrofton_PolygonApproximation
import Definitions.hex_ae.hex_1c.Def_HumanVerification_CauchyCrofton_HausdorffMonotonicity
import Definitions.hex_4f.hex_03.Def_HumanVerification_CauchyCroftonStatement
import Definitions.hex_14.hex_29.Def_HumanVerification_CauchyCrofton_Theorem
import Theorems.hex_a2.hex_3f.Thm_HumanVerification_CauchyCrofton_cPerimeter_mono
import Theorems.hex_d2.hex_61.Thm_HumanVerification_CauchyCrofton_cPerimeter_ne_top
import Theorems.hex_f2.hex_f2.Thm_HumanVerification_CauchyCrofton_cPerimeter_scalePos
import Theorems.hex_c9.hex_bb.Thm_HumanVerification_CauchyCrofton_eq_of_forall_one_lt_mul
import Theorems.hex_8f.hex_97.Thm_HumanVerification_CauchyCrofton_exists_polygon_sandwich
import Theorems.hex_4c.hex_3d.Thm_HumanVerification_CauchyCrofton_hPerimeter_mono
import Theorems.hex_41.hex_bd.Thm_HumanVerification_CauchyCrofton_hPerimeter_scalePos
import Theorems.hex_f7.hex_25.Thm_HumanVerification_CauchyCrofton_inner_rot
import Theorems.hex_36.hex_34.Thm_HumanVerification_CauchyCrofton_nearestPoint_eq_self
import Theorems.hex_92.hex_4c.Thm_HumanVerification_CauchyCrofton_nearestPoint_mem
import Theorems.hex_c6.hex_46.Thm_HumanVerification_CauchyCrofton_polyBody_carrier
import Theorems.hex_7a.hex_9f.Thm_HumanVerification_CauchyCrofton_polySet_subset
import Theorems.hex_62.hex_4f.Thm_HumanVerification_CauchyCrofton_polygon_hPerimeter_eq_cPerimeter
import Theorems.hex_2b.hex_48.Thm_HumanVerification_CauchyCrofton_uniformAngles_m
import Theorems.hex_e3.hex_e0.Thm_NRR_Geometry_ConvexBody_SupportFunctionContinuousFamily_scalePos
import Theorems.hex_1e.hex_fc.Thm_NRR_Geometry_ConvexBody_WidthContinuousFamily_scalePos
import Theorems.hex_dc.hex_9b.Thm_NRR_Geometry_ConvexBody_closure_eq
import Theorems.hex_cd.hex_d2.Thm_NRR_Geometry_ConvexBody_coe_mk
import Theorems.hex_4c.hex_6a.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_carrier
import Theorems.hex_9f.hex_19.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_id
import Theorems.hex_64.hex_64.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_symm
import Theorems.hex_ba.hex_60.Thm_NRR_Geometry_ConvexBody_imageLinearIsometryEquiv_carrier
import Theorems.hex_f0.hex_65.Thm_NRR_Geometry_ConvexBody_interior_subset
import Theorems.hex_aa.hex_2e.Thm_NRR_Geometry_ConvexBody_mem_carrier
import Theorems.hex_81.hex_90.Thm_NRR_Geometry_ConvexBody_mem_coe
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
import Theorems.hex_e0.hex_0c.Thm_NRR_Geometry_planarPerimeter_neg
import Theorems.hex_06.hex_e3.Thm_NRR_Geometry_planarPerimeter_scalePos
import Theorems.hex_60.hex_60.Thm_NRR_Geometry_planarPerimeter_translate
import Theorems.hex_b2.hex_a7.Thm_NRR_Geometry_widthFunction_neg_body
import Theorems.hex_dd.hex_09.Thm_NRR_HumanExport_ConvexFigureModel_carrier_ofBody_apply
import Theorems.hex_28.hex_61.Thm_NRR_HumanExport_ConvexFigureModel_toBody_carrier
import Theorems.hex_a8.hex_8f.Thm_NRR_SolidConvexBody_coe_ofConvexBody
import Theorems.hex_03.hex_01.Thm_NRR_ZeroSum_smul_def
import Theorems.hex_c3.hex_ae.Thm_P2M_HumanVerification_CauchyCrofton_uniformAngles___8b2a1a250e2e
attribute [local simp] HumanVerification.CauchyCrofton.inner_rot
attribute [local simp] HumanVerification.CauchyCrofton.nearestPoint_eq_self
attribute [local simp] HumanVerification.CauchyCrofton.nearestPoint_mem
attribute [local simp] HumanVerification.CauchyCrofton.polyBody_carrier
attribute [local simp] HumanVerification.CauchyCrofton.uniformAngles_m
attribute [local simp] NRR.Geometry.ConvexBody.closure_eq
attribute [local simp] NRR.Geometry.ConvexBody.coe_mk
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_id
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_symm
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearIsometryEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_coe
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
attribute [local simp] NRR.Geometry.planarPerimeter_neg
attribute [local simp] NRR.Geometry.planarPerimeter_scalePos
attribute [local simp] NRR.Geometry.planarPerimeter_translate
attribute [local simp] NRR.Geometry.widthFunction_neg_body
attribute [local simp] NRR.HumanExport.ConvexFigureModel.carrier_ofBody_apply
attribute [local simp] NRR.HumanExport.ConvexFigureModel.toBody_carrier
attribute [local simp] NRR.SolidConvexBody.coe_ofConvexBody
attribute [local simp] NRR.ZeroSum.smul_def
attribute [local simp] P2M_HumanVerification_CauchyCrofton_uniformAngles___8b2a1a250e2e



set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
namespace HumanVerification.CauchyCrofton
theorem _root_.solution
    (K : Body) (h0 : (0 : Point2) ∈ interior (K : Set Point2)) :
    hPerimeter K = cPerimeter K := by
  have hkey : ∀ r : ℝ, 1 < r →
      hPerimeter K ≤ ENNReal.ofReal r * cPerimeter K ∧
      cPerimeter K ≤ ENNReal.ofReal r * hPerimeter K := by
    intro r hr
    have hr0 : (0 : ℝ) < r := lt_trans zero_lt_one hr
    obtain ⟨A, hA⟩ := exists_polygon_sandwich K h0 hr
    set P : Body := polyBody K A h0 with hP
    have hPK : (P : Set Point2) ⊆ (K : Set Point2) := by
      rw [hP, polyBody_carrier]
      exact polySet_subset (interior_subset h0)
    have hKrP : (K : Set Point2) ⊆ ((P.scalePos r hr0 : Body) : Set Point2) := by
      intro x hx
      rw [NRR.Geometry.ConvexBody.scalePos_carrier]
      refine ⟨r⁻¹ • x, ?_, ?_⟩
      · rw [hP, polyBody_carrier]
        exact hA ⟨x, hx, rfl⟩
      · show r • r⁻¹ • x = x
        rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
    have hpoly : hPerimeter P = cPerimeter P := polygon_hPerimeter_eq_cPerimeter h0
    constructor
    · calc hPerimeter K ≤ hPerimeter (P.scalePos r hr0) := hPerimeter_mono hKrP
        _ = ENNReal.ofReal r * hPerimeter P := hPerimeter_scalePos P hr0
        _ = ENNReal.ofReal r * cPerimeter P := by rw [hpoly]
        _ ≤ ENNReal.ofReal r * cPerimeter K := mul_le_mul_right (cPerimeter_mono hPK) _
    · calc cPerimeter K ≤ cPerimeter (P.scalePos r hr0) := cPerimeter_mono hKrP
        _ = ENNReal.ofReal r * cPerimeter P := cPerimeter_scalePos P hr0
        _ = ENNReal.ofReal r * hPerimeter P := by rw [hpoly]
        _ ≤ ENNReal.ofReal r * hPerimeter K := mul_le_mul_right (hPerimeter_mono hPK) _
  have hfin : hPerimeter K ≠ ⊤ := by
    have h2 := (hkey 2 (by norm_num)).1
    refine ne_top_of_le_ne_top ?_ h2
    simp [ENNReal.mul_eq_top, cPerimeter_ne_top K]
  exact eq_of_forall_one_lt_mul hfin (cPerimeter_ne_top K)
    (fun r hr => (hkey r hr).1) (fun r hr => (hkey r hr).2)
end HumanVerification.CauchyCrofton
