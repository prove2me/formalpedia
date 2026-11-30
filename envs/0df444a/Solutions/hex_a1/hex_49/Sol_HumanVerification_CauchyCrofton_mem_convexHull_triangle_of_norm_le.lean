-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.mem_convexHull_triangle_of_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:36:56.007489+00:00
-- url     : https://prove2.me/submissions/5ec33005-53d6-4edf-ba56-cb0abd6288ce

import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
import Definitions.hex_a5.hex_31.Def_HumanVerification_CauchyCrofton_PolygonApproximation
import Theorems.hex_2b.hex_48.Thm_HumanVerification_CauchyCrofton_uniformAngles_m
import Theorems.hex_c3.hex_ae.Thm_P2M_HumanVerification_CauchyCrofton_uniformAngles___8b2a1a250e2e
import Theorems.hex_f0.hex_a5.Thm_HumanVerification_CauchyCrofton_circleVec_cone_identity
import Theorems.hex_f7.hex_25.Thm_HumanVerification_CauchyCrofton_inner_rot
import Theorems.hex_c6.hex_46.Thm_HumanVerification_CauchyCrofton_polyBody_carrier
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
attribute [local simp] HumanVerification.CauchyCrofton.inner_rot
attribute [local simp] HumanVerification.CauchyCrofton.polyBody_carrier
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


attribute [local simp] HumanVerification.CauchyCrofton.uniformAngles_m
attribute [local simp] HumanVerification.CauchyCrofton.uniformAngles_θ

set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
namespace HumanVerification.CauchyCrofton
theorem _root_.solution {α γ t : ℝ} (hαt : α ≤ t) (htγ : t ≤ γ)
    (hlt : γ - α < Real.pi) {a b L s : ℝ} (hL : 0 < L) (ha : L ≤ a) (hb : L ≤ b)
    (hs : 0 ≤ s) (hsle : s ≤ L * Real.cos ((γ - α) / 2)) :
    s • circleVec t ∈ convexHull ℝ ({0, a • circleVec α, b • circleVec γ} : Set Point2) := by
  have hapos : 0 < a := lt_of_lt_of_le hL ha
  have hbpos : 0 < b := lt_of_lt_of_le hL hb
  have hmem0 : (0 : Point2) ∈ convexHull ℝ ({0, a • circleVec α, b • circleVec γ} : Set Point2) :=
    subset_convexHull _ _ (by simp)
  have hmemX : a • circleVec α
      ∈ convexHull ℝ ({0, a • circleVec α, b • circleVec γ} : Set Point2) :=
    subset_convexHull _ _ (by simp)
  have hmemY : b • circleVec γ
      ∈ convexHull ℝ ({0, a • circleVec α, b • circleVec γ} : Set Point2) :=
    subset_convexHull _ _ (by simp)
  have hconv := convex_convexHull ℝ ({0, a • circleVec α, b • circleVec γ} : Set Point2)
  rcases eq_or_lt_of_le (le_trans hαt htγ) with heq | hαγ
  · -- degenerate sector
    have ht : t = α := le_antisymm (by rw [heq]; exact htγ) hαt
    have hsL : s ≤ L := by
      have : (γ - α) / 2 = 0 := by rw [← heq]; ring
      rw [this, Real.cos_zero, mul_one] at hsle
      exact hsle
    have hsa : s / a ≤ 1 := by
      rw [div_le_one hapos]
      linarith
    have hpt : s • circleVec t = (s / a) • (a • circleVec α) + (1 - s / a) • (0 : Point2) := by
      rw [ht, smul_zero, add_zero, smul_smul, div_mul_cancel₀ _ hapos.ne']
    rw [hpt]
    exact hconv hmemX hmem0 (by positivity) (by linarith) (by ring)
  · -- nondegenerate sector
    have hδ : 0 < γ - α := by linarith
    have hsγα : 0 < Real.sin (γ - α) := Real.sin_pos_of_pos_of_lt_pi hδ hlt
    have hcos : 0 < Real.cos ((γ - α) / 2) := by
      apply Real.cos_pos_of_mem_Ioo
      constructor <;> [linarith [Real.pi_pos]; linarith]
    set c1 : ℝ := s * Real.sin (γ - t) / (a * Real.sin (γ - α)) with hc1
    set c2 : ℝ := s * Real.sin (t - α) / (b * Real.sin (γ - α)) with hc2
    have hs1 : 0 ≤ Real.sin (γ - t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hs2 : 0 ≤ Real.sin (t - α) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hc1nn : 0 ≤ c1 := by rw [hc1]; positivity
    have hc2nn : 0 ≤ c2 := by rw [hc2]; positivity
    -- the coefficients sum to at most one
    have hsum : c1 + c2 ≤ 1 := by
      have hsin_sum : Real.sin (γ - t) + Real.sin (t - α)
          = 2 * Real.sin ((γ - α) / 2) * Real.cos ((γ + α - 2 * t) / 2) := by
        rw [Real.sin_add_sin]
        congr 2 <;> ring_nf
      have hsin_gap : Real.sin (γ - α) = 2 * Real.sin ((γ - α) / 2) * Real.cos ((γ - α) / 2) := by
        rw [show γ - α = 2 * ((γ - α) / 2) by ring, Real.sin_two_mul]
        ring_nf
      have hhalfpos : 0 < Real.sin ((γ - α) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
      have hcosle : Real.cos ((γ + α - 2 * t) / 2) ≤ 1 := Real.cos_le_one _
      have hbound : c1 + c2 ≤ s * (Real.sin (γ - t) + Real.sin (t - α)) / (L * Real.sin (γ - α)) := by
        rw [hc1, hc2]
        have e1 : s * Real.sin (γ - t) / (a * Real.sin (γ - α))
            ≤ s * Real.sin (γ - t) / (L * Real.sin (γ - α)) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right ha hsγα.le
        have e2 : s * Real.sin (t - α) / (b * Real.sin (γ - α))
            ≤ s * Real.sin (t - α) / (L * Real.sin (γ - α)) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right hb hsγα.le
        have : s * (Real.sin (γ - t) + Real.sin (t - α)) / (L * Real.sin (γ - α))
            = s * Real.sin (γ - t) / (L * Real.sin (γ - α))
              + s * Real.sin (t - α) / (L * Real.sin (γ - α)) := by
          field_simp
        rw [this]
        linarith
      have hnum : s * (Real.sin (γ - t) + Real.sin (t - α))
          ≤ s * (2 * Real.sin ((γ - α) / 2)) := by
        rw [hsin_sum]
        have h1 : 2 * Real.sin ((γ - α) / 2) * Real.cos ((γ + α - 2 * t) / 2)
            ≤ 2 * Real.sin ((γ - α) / 2) := by
          nlinarith [hhalfpos, hcosle]
        exact mul_le_mul_of_nonneg_left h1 hs
      have hfinal : s * (2 * Real.sin ((γ - α) / 2)) / (L * Real.sin (γ - α)) ≤ 1 := by
        rw [hsin_gap, div_le_one (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right hsle
          (by positivity : (0:ℝ) ≤ 2 * Real.sin ((γ - α) / 2))]
      have hstep : s * (Real.sin (γ - t) + Real.sin (t - α)) / (L * Real.sin (γ - α))
          ≤ s * (2 * Real.sin ((γ - α) / 2)) / (L * Real.sin (γ - α)) := by
        apply div_le_div_of_nonneg_right hnum (by positivity) |>.trans_eq rfl
      linarith
    -- the point is the corresponding combination
    have hpt : s • circleVec t = c1 • (a • circleVec α) + c2 • (b • circleVec γ) := by
      rw [smul_smul, smul_smul]
      have e1 : c1 * a = s * Real.sin (γ - t) / Real.sin (γ - α) := by
        rw [hc1]; field_simp
      have e2 : c2 * b = s * Real.sin (t - α) / Real.sin (γ - α) := by
        rw [hc2]; field_simp
      rw [e1, e2]
      have hcone := circleVec_cone_identity α t γ
      have : (s / Real.sin (γ - α)) • (Real.sin (γ - t) • circleVec α
          + Real.sin (t - α) • circleVec γ)
          = (s / Real.sin (γ - α)) • (Real.sin (γ - α) • circleVec t) := by
        rw [hcone]
      rw [smul_add, smul_smul, smul_smul, smul_smul] at this
      rw [show s * Real.sin (γ - t) / Real.sin (γ - α)
          = s / Real.sin (γ - α) * Real.sin (γ - t) by ring,
        show s * Real.sin (t - α) / Real.sin (γ - α)
          = s / Real.sin (γ - α) * Real.sin (t - α) by ring]
      rw [this, div_mul_cancel₀ _ hsγα.ne']
    rw [hpt]
    have hgen : ∀ (c d : ℝ) (X Y : Point2), 0 < c + d →
        (c + d) • ((c / (c + d)) • X + (d / (c + d)) • Y) + (1 - (c + d)) • (0 : Point2)
          = c • X + d • Y := by
      intro c d X Y h
      rw [smul_zero, add_zero, smul_add, smul_smul, smul_smul,
        mul_div_cancel₀ _ h.ne', mul_div_cancel₀ _ h.ne']
    rcases eq_or_lt_of_le (by positivity : (0:ℝ) ≤ c1 + c2) with hzero | hpos
    · have hc10 : c1 = 0 := by linarith
      have hc20 : c2 = 0 := by linarith
      rw [hc10, hc20, zero_smul, zero_smul, add_zero]
      exact hmem0
    · have hZ : (c1 / (c1 + c2)) • (a • circleVec α) + (c2 / (c1 + c2)) • (b • circleVec γ)
          ∈ convexHull ℝ ({0, a • circleVec α, b • circleVec γ} : Set Point2) := by
        refine hconv hmemX hmemY (by positivity) (by positivity) ?_
        field_simp
      have hcomb := hconv hZ hmem0 hpos.le (by linarith)
        (by ring : (c1 + c2) + (1 - (c1 + c2)) = 1)
      rw [hgen c1 c2 (a • circleVec α) (b • circleVec γ) hpos] at hcomb
      exact hcomb
end HumanVerification.CauchyCrofton
