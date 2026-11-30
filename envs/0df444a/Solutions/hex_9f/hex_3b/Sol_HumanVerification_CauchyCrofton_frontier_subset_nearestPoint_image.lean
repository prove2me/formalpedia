-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.frontier_subset_nearestPoint_image
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:02:23.699562+00:00
-- url     : https://prove2.me/submissions/461cb3e6-3f5a-4248-aff4-d99941b7bcb0

import Definitions.hex_e3.hex_e5.Def_HumanVerification_CauchyCrofton_NearestProjection
import Definitions.hex_ae.hex_1c.Def_HumanVerification_CauchyCrofton_HausdorffMonotonicity
import Theorems.hex_22.hex_ae.Thm_HumanVerification_CauchyCrofton_exists_supporting_direction
import Theorems.hex_a1.hex_eb.Thm_HumanVerification_CauchyCrofton_exists_frontier_point_on_ray
import Theorems.hex_36.hex_34.Thm_HumanVerification_CauchyCrofton_nearestPoint_eq_self
import Theorems.hex_eb.hex_67.Thm_HumanVerification_CauchyCrofton_nearestPoint_inner_le_zero
import Theorems.hex_92.hex_4c.Thm_HumanVerification_CauchyCrofton_nearestPoint_mem
import Theorems.hex_dc.hex_9b.Thm_NRR_Geometry_ConvexBody_closure_eq
import Theorems.hex_cd.hex_d2.Thm_NRR_Geometry_ConvexBody_coe_mk
import Theorems.hex_90.hex_17.Thm_NRR_Geometry_ConvexBody_frontier_subset
import Theorems.hex_4c.hex_6a.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_carrier
import Theorems.hex_9f.hex_19.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_id
import Theorems.hex_64.hex_64.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_symm
import Theorems.hex_ba.hex_60.Thm_NRR_Geometry_ConvexBody_imageLinearIsometryEquiv_carrier
import Theorems.hex_aa.hex_b6.Thm_NRR_Geometry_ConvexBody_isClosed
import Theorems.hex_66.hex_49.Thm_NRR_Geometry_ConvexBody_isCompact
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
attribute [local simp] HumanVerification.CauchyCrofton.nearestPoint_eq_self
attribute [local simp] HumanVerification.CauchyCrofton.nearestPoint_mem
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



set_option autoImplicit true
open Set MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
namespace HumanVerification.CauchyCrofton
theorem _root_.solution
    {K L : Body} (hKL : (K : Set Point2) ⊆ (L : Set Point2)) :
    frontier (K : Set Point2) ⊆ nearestPoint K '' frontier (L : Set Point2) := by
  intro x hx
  have hxK : x ∈ (K : Set Point2) := K.isCompact.isClosed.frontier_subset hx
  obtain ⟨n, hn, hsupp⟩ := exists_supporting_direction K hx
  obtain ⟨t, ht0, hyfront, -⟩ := exists_frontier_point_on_ray L (hKL hxK) hn
  set y : Point2 := x + t • n with hy
  refine ⟨y, hyfront, ?_⟩
  set p : Point2 := nearestPoint K y with hp
  have hpK : p ∈ (K : Set Point2) := nearestPoint_mem K y
  have h1 : (inner ℝ (y - p) (x - p) : ℝ) ≤ 0 := nearestPoint_inner_le_zero K y hxK
  have h2 : (inner ℝ (y - x) (p - x) : ℝ) ≤ 0 := by
    rw [hy]
    have hyx : x + t • n - x = t • n := by abel
    rw [hyx, real_inner_smul_left]
    have := hsupp p hpK
    have hinner : (inner ℝ n (p - x) : ℝ) = (inner ℝ p n : ℝ) - (inner ℝ x n : ℝ) := by
      rw [inner_sub_right, real_inner_comm n p, real_inner_comm n x]
    rw [hinner]
    have : (inner ℝ p n : ℝ) - (inner ℝ x n : ℝ) ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos ht0 this
  have hsq : ‖x - p‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq]
    have hexp : (inner ℝ (x - p) (x - p) : ℝ)
        = (inner ℝ (y - p) (x - p) : ℝ) + (inner ℝ (y - x) (p - x) : ℝ) := by
      simp only [inner_sub_left, inner_sub_right]
      ring
    rw [hexp]
    linarith
  have : ‖x - p‖ = 0 := by nlinarith [norm_nonneg (x - p)]
  have hxp : x = p := sub_eq_zero.mp (norm_eq_zero.mp this)
  exact hxp.symm
end HumanVerification.CauchyCrofton
