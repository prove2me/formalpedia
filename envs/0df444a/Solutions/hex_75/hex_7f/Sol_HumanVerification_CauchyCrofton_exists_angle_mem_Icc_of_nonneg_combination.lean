-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.exists_angle_mem_Icc_of_nonneg_combination
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:48:55.968924+00:00
-- url     : https://prove2.me/submissions/b699d64d-6854-4b2b-9483-0ee996ac3745

import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Theorems.hex_f7.hex_25.Thm_HumanVerification_CauchyCrofton_inner_rot
import Theorems.hex_a1.hex_2a.Thm_HumanVerification_CauchyCrofton_cross_smul_left
import Theorems.hex_32.hex_fa.Thm_HumanVerification_CauchyCrofton_cross_smul_right
import Theorems.hex_af.hex_38.Thm_HumanVerification_CauchyCrofton_cross_add_right
import Theorems.hex_32.hex_e3.Thm_HumanVerification_CauchyCrofton_cross_add_left
import Theorems.hex_e5.hex_6c.Thm_HumanVerification_CauchyCrofton_cross_self
import Theorems.hex_05.hex_ed.Thm_HumanVerification_CauchyCrofton_cross_circleVec
import Theorems.hex_6a.hex_77.Thm_HumanVerification_CauchyCrofton_exists_angle
import Theorems.hex_dc.hex_9b.Thm_NRR_Geometry_ConvexBody_closure_eq
import Theorems.hex_cd.hex_d2.Thm_NRR_Geometry_ConvexBody_coe_mk
import Theorems.hex_4c.hex_6a.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_carrier
import Theorems.hex_9f.hex_19.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_id
import Theorems.hex_64.hex_64.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_symm
import Theorems.hex_ba.hex_60.Thm_NRR_Geometry_ConvexBody_imageLinearIsometryEquiv_carrier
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


attribute [local simp] HumanVerification.CauchyCrofton.inner_rot

set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
namespace HumanVerification.CauchyCrofton
theorem _root_.solution
    {α γ : ℝ} (hαγ : α < γ) (hlt : γ - α < Real.pi) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hne : A • circleVec α + B • circleVec γ ≠ 0) :
    ∃ β ∈ Set.Icc α γ, A • circleVec α + B • circleVec γ
      = ‖A • circleVec α + B • circleVec γ‖ • circleVec β := by
  have hsγα : 0 < Real.sin (γ - α) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) hlt
  set y : Point2 := A • circleVec α + B • circleVec γ with hy
  have hynorm : 0 < ‖y‖ := norm_pos_iff.2 hne
  obtain ⟨β, hβmem, hβ⟩ := exists_angle y α
  refine ⟨β, ⟨hβmem.1, ?_⟩, hβ⟩
  -- first cross product : `sin (β - α) ≥ 0`
  have hc1 : cross (circleVec α) y = ‖y‖ * Real.sin (β - α) := by
    conv_lhs => rw [hβ]
    rw [cross_smul_right, cross_circleVec]
  have hc1' : cross (circleVec α) y = B * Real.sin (γ - α) := by
    rw [hy, cross_add_right, cross_smul_right, cross_smul_right, cross_self,
      cross_circleVec]
    ring
  have hs1 : 0 ≤ Real.sin (β - α) := by
    have : 0 ≤ ‖y‖ * Real.sin (β - α) := by
      rw [← hc1, hc1']
      positivity
    nlinarith
  have hβπ : β - α ≤ Real.pi := by
    by_contra hcon
    push Not at hcon
    have h2 : β - α - Real.pi < Real.pi := by
      have := hβmem.2
      simp only [Set.mem_Ico] at *
      linarith
    have hneg : Real.sin (β - α) < 0 := by
      have hpos := Real.sin_pos_of_pos_of_lt_pi (x := β - α - Real.pi) (by linarith) h2
      have : Real.sin (β - α) = -Real.sin (β - α - Real.pi) := by
        rw [show β - α = (β - α - Real.pi) + Real.pi by ring, Real.sin_add_pi]
        ring_nf
      rw [this]
      linarith
    linarith
  -- second cross product : `sin (γ - β) ≥ 0`
  have hc2 : cross y (circleVec γ) = ‖y‖ * Real.sin (γ - β) := by
    conv_lhs => rw [hβ]
    rw [cross_smul_left, cross_circleVec]
  have hc2' : cross y (circleVec γ) = A * Real.sin (γ - α) := by
    rw [hy, cross_add_left, cross_smul_left, cross_smul_left, cross_self,
      cross_circleVec]
    ring
  have hs2 : 0 ≤ Real.sin (γ - β) := by
    have : 0 ≤ ‖y‖ * Real.sin (γ - β) := by
      rw [← hc2, hc2']
      positivity
    nlinarith
  by_contra hcon
  push Not at hcon
  have hneg : Real.sin (γ - β) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  linarith
end HumanVerification.CauchyCrofton
