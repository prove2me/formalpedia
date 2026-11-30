-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.blocking
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:02:06.860056+00:00
-- url     : https://prove2.me/submissions/13d9b6f9-18ad-4185-891c-b6efd269090b

import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Theorems.hex_f7.hex_25.Thm_HumanVerification_CauchyCrofton_inner_rot
import Theorems.hex_f0.hex_a5.Thm_HumanVerification_CauchyCrofton_circleVec_cone_identity
import Theorems.hex_d1.hex_f7.Thm_HumanVerification_CauchyCrofton_inner_le_inner_radPt
import Theorems.hex_dc.hex_9b.Thm_NRR_Geometry_ConvexBody_closure_eq
import Theorems.hex_cd.hex_d2.Thm_NRR_Geometry_ConvexBody_coe_mk
import Theorems.hex_ad.hex_e6.Thm_NRR_Geometry_ConvexBody_convex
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
variable {K : Body}
namespace HumanVerification.CauchyCrofton
theorem _root_.solution {α β γ : ℝ} (hαβ : α < β) (hβγ : β < γ) (hlt : γ - α ≤ Real.pi)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hx : a • circleVec α ∈ (K : Set Point2)) (hy : c • circleVec γ ∈ (K : Set Point2))
    {n : Point2}
    (hxn : 0 < (inner ℝ (a • circleVec α) n : ℝ))
    (hyn : 0 < (inner ℝ (c • circleVec γ) n : ℝ)) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
      (1 - lam) * (inner ℝ (a • circleVec α) n : ℝ)
          + lam * (inner ℝ (c • circleVec γ) n : ℝ)
        ≤ (inner ℝ (radPt K β) n : ℝ) := by
  have hβα : 0 < β - α := by linarith
  have hγβ : 0 < γ - β := by linarith
  have hp : 0 < Real.sin (γ - β) :=
    Real.sin_pos_of_pos_of_lt_pi hγβ (by linarith)
  have hq : 0 < Real.sin (β - α) :=
    Real.sin_pos_of_pos_of_lt_pi hβα (by linarith)
  have hsnn : 0 ≤ Real.sin (γ - α) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hlt
  have hid := circleVec_cone_identity α β γ
  have hXa : 0 < (inner ℝ (circleVec α) n : ℝ) := by
    rw [real_inner_smul_left] at hxn; nlinarith
  have hYc : 0 < (inner ℝ (circleVec γ) n : ℝ) := by
    rw [real_inner_smul_left] at hyn; nlinarith
  rcases eq_or_lt_of_le hsnn with hs0 | hspos
  · exfalso
    have := congrArg (fun z : Point2 => (inner ℝ z n : ℝ)) hid
    simp only [inner_add_left, real_inner_smul_left, ← hs0, zero_mul] at this
    nlinarith
  · set S : ℝ := Real.sin (γ - β) / a + Real.sin (β - α) / c with hS
    have hSpos : 0 < S := by positivity
    refine ⟨(Real.sin (β - α) / c) / S, by positivity, ?_, ?_⟩
    · rw [div_lt_one hSpos, hS]
      have : 0 < Real.sin (γ - β) / a := by positivity
      linarith
    · set lam : ℝ := (Real.sin (β - α) / c) / S with hlam
      have hlam0 : 0 < lam := by positivity
      have hlam1 : lam < 1 := by
        rw [hlam, div_lt_one hSpos, hS]
        have : 0 < Real.sin (γ - β) / a := by positivity
        linarith
      have hcomb : (1 - lam) • (a • circleVec α) + lam • (c • circleVec γ)
          = (Real.sin (γ - α) / S) • circleVec β := by
        rw [smul_smul, smul_smul]
        have e1 : (1 - lam) * a = Real.sin (γ - β) / S := by
          rw [hlam, hS]; field_simp; ring
        have e2 : lam * c = Real.sin (β - α) / S := by
          rw [hlam, hS]; field_simp
        rw [e1, e2, div_eq_inv_mul (Real.sin (γ - β)), div_eq_inv_mul (Real.sin (β - α)),
          div_eq_inv_mul (Real.sin (γ - α)), ← smul_smul, ← smul_smul, ← smul_smul,
          ← smul_add, hid]
      have hmem : (Real.sin (γ - α) / S) • circleVec β ∈ (K : Set Point2) := by
        rw [← hcomb]
        exact K.convex hx hy (by linarith) hlam0.le (by ring)
      have hμ : 0 < Real.sin (γ - α) / S := by positivity
      have hinner : (inner ℝ ((Real.sin (γ - α) / S) • circleVec β) n : ℝ)
          = (1 - lam) * (inner ℝ (a • circleVec α) n : ℝ)
            + lam * (inner ℝ (c • circleVec γ) n : ℝ) := by
        rw [← hcomb]
        simp [inner_add_left, real_inner_smul_left]
      have hnn : 0 ≤ (inner ℝ ((Real.sin (γ - α) / S) • circleVec β) n : ℝ) := by
        rw [hinner]; nlinarith
      have := inner_le_inner_radPt hμ hmem hnn
      rw [hinner] at this
      exact this
end HumanVerification.CauchyCrofton
