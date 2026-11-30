-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.exists_polygon_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:51:30.037966+00:00
-- url     : https://prove2.me/submissions/7459e5db-d27a-4548-ab0d-13da995bef00

import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
import Definitions.hex_a5.hex_31.Def_HumanVerification_CauchyCrofton_PolygonApproximation
import Theorems.hex_2b.hex_48.Thm_HumanVerification_CauchyCrofton_uniformAngles_m
import Theorems.hex_c3.hex_ae.Thm_P2M_HumanVerification_CauchyCrofton_uniformAngles___8b2a1a250e2e
import Theorems.hex_a1.hex_49.Thm_HumanVerification_CauchyCrofton_mem_convexHull_triangle_of_norm_le
import Theorems.hex_be.hex_3b.Thm_HumanVerification_CauchyCrofton_exists_inner_outer_radius
import Theorems.hex_c1.hex_e2.Thm_HumanVerification_CauchyCrofton_add_ball_subset_of_smul
import Theorems.hex_6a.hex_77.Thm_HumanVerification_CauchyCrofton_exists_angle
import Theorems.hex_f7.hex_25.Thm_HumanVerification_CauchyCrofton_inner_rot
import Theorems.hex_78.hex_56.Thm_HumanVerification_CauchyCrofton_le_rad
import Theorems.hex_dc.hex_34.Thm_HumanVerification_CauchyCrofton_norm_circleVec_sub_le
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
theorem _root_.solution (K : Body) (h0 : (0 : Point2) ∈ interior (K : Set Point2))
    {r : ℝ} (hr : 1 < r) :
    ∃ A : AngleSystem, r⁻¹ • (K : Set Point2) ⊆ polySet K A := by
  have hpi := Real.pi_pos
  obtain ⟨ρ, R, hρ, hR, hball, hbdd⟩ := exists_inner_outer_radius K h0
  have hr0 : (0 : ℝ) < r := lt_trans zero_lt_one hr
  have hrinv0 : (0 : ℝ) < r⁻¹ := by positivity
  have hrinv1 : r⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]; right; exact hr
  set η : ℝ := (1 - r⁻¹) * ρ with hη
  have h1r : 0 < 1 - r⁻¹ := by linarith
  have hηpos : 0 < η := by rw [hη]; positivity
  set c0 : ℝ := R / (R + η / 2) with hc0
  have hc0lt : c0 < 1 := by
    rw [hc0, div_lt_one (by linarith)]
    linarith
  set δ0 : ℝ := Real.sqrt (2 * (1 - c0)) with hδ0
  have hδ0pos : 0 < δ0 := Real.sqrt_pos.2 (by linarith)
  have hδ0cos : ∀ y : ℝ, |y| < δ0 → c0 < Real.cos y := by
    intro y hy
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [Real.cos_zero]; linarith
    · have hsq : y ^ 2 < 2 * (1 - c0) := by
        have h1 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
        have h2 : |y| ^ 2 < δ0 ^ 2 := by
          nlinarith [abs_nonneg y]
        rw [h1]
        calc |y| ^ 2 < δ0 ^ 2 := h2
          _ = 2 * (1 - c0) := Real.sq_sqrt (by linarith)
      have := Real.one_sub_sq_div_two_lt_cos hy0
      linarith
  -- choose the number of directions
  set ε0 : ℝ := min (η / (2 * R)) δ0 with hε0
  have hε0pos : 0 < ε0 := lt_min (by positivity) hδ0pos
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * Real.pi / ε0)
  set M : ℕ := max 5 n with hM
  have hM5 : 5 ≤ M := le_max_left _ _
  have hMn : (n : ℝ) ≤ M := by exact_mod_cast le_max_right 5 n
  have hMpos : (0 : ℝ) < M := by
    have : (0 : ℕ) < M := by omega
    exact_mod_cast this
  have hδsmall : 2 * Real.pi / M < ε0 := by
    rw [div_lt_iff₀ hMpos]
    rw [div_lt_iff₀ hε0pos] at hn
    nlinarith
  refine ⟨uniformAngles M hM5, ?_⟩
  set A := uniformAngles M hM5 with hA
  have hgapval : ∀ j : ℤ, A.θ (j + 1) - A.θ j = 2 * Real.pi / M := by
    intro j
    simp only [hA, uniformAngles]
    push_cast
    ring
  intro x hx
  rcases eq_or_ne x 0 with rfl | hxne
  · exact zero_mem_polySet
  have hxR : ‖x‖ ≤ R := by
    obtain ⟨z, hz, rfl⟩ := hx
    have hzR : ‖z‖ ≤ R := by
      have := hbdd hz
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hrinv0.le]
    nlinarith [norm_nonneg z]
  obtain ⟨t, -, hxt⟩ := exists_angle x 0
  obtain ⟨j, hj1, hj2⟩ := A.exists_index t
  -- both neighbouring rays reach beyond `‖x‖ + η/2`
  have hkey : ∀ i : ℤ, |A.θ i - t| ≤ 2 * Real.pi / M → ‖x‖ + η / 2 ≤ rad K (A.θ i) := by
    intro i hi
    have hmem : (‖x‖ + η / 2) • circleVec (A.θ i) ∈ (K : Set Point2) := by
      refine add_ball_subset_of_smul hball hr hx ?_
      have hsplit : (‖x‖ + η / 2) • circleVec (A.θ i) - x
          = (η / 2) • circleVec (A.θ i) + ‖x‖ • (circleVec (A.θ i) - circleVec t) := by
        nth_rewrite 2 [hxt]
        module
      rw [hsplit]
      have hb1 : ‖(η / 2) • circleVec (A.θ i)‖ = η / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ η / 2),
          norm_circleVec, mul_one]
      have hb2 : ‖‖x‖ • (circleVec (A.θ i) - circleVec t)‖ ≤ R * (2 * Real.pi / M) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
        have h1 : ‖circleVec (A.θ i) - circleVec t‖ ≤ 2 * Real.pi / M :=
          le_trans (norm_circleVec_sub_le _ _) hi
        have h2 : (0:ℝ) ≤ 2 * Real.pi / M := by positivity
        nlinarith [norm_nonneg x]
      have hsmall : R * (2 * Real.pi / M) < η / 2 := by
        have hle : 2 * Real.pi / M < η / (2 * R) := lt_of_lt_of_le hδsmall (min_le_left _ _)
        rw [lt_div_iff₀ (by positivity)] at hle
        nlinarith
      calc ‖(η / 2) • circleVec (A.θ i) + ‖x‖ • (circleVec (A.θ i) - circleVec t)‖
          ≤ ‖(η / 2) • circleVec (A.θ i)‖ + ‖‖x‖ • (circleVec (A.θ i) - circleVec t)‖ :=
            norm_add_le _ _
        _ ≤ η / 2 + R * (2 * Real.pi / M) := by rw [hb1]; linarith
        _ < η := by rw [hη] at hηpos ⊢; linarith
    exact le_rad (by positivity) hmem
  have hgap := hgapval j
  have ha := hkey j (by rw [abs_of_nonpos (by linarith)]; linarith)
  have hb := hkey (j + 1) (by rw [abs_of_nonneg (by linarith)]; linarith)
  -- the sector estimate
  have hLpos : 0 < ‖x‖ + η / 2 := by positivity
  have hcos : c0 < Real.cos ((A.θ (j + 1) - A.θ j) / 2) := by
    apply hδ0cos
    rw [hgap, abs_of_nonneg (by positivity)]
    have : 2 * Real.pi / M < δ0 := lt_of_lt_of_le hδsmall (min_le_right _ _)
    linarith
  have hratio : ‖x‖ / (‖x‖ + η / 2) ≤ c0 := by
    rw [hc0, div_le_div_iff₀ hLpos (by linarith)]
    nlinarith [norm_nonneg x]
  have hsle : ‖x‖ ≤ (‖x‖ + η / 2) * Real.cos ((A.θ (j + 1) - A.θ j) / 2) := by
    have h1 : ‖x‖ / (‖x‖ + η / 2) < Real.cos ((A.θ (j + 1) - A.θ j) / 2) := by
      linarith
    rw [div_lt_iff₀ hLpos] at h1
    linarith
  have hmem := mem_convexHull_triangle_of_norm_le (α := A.θ j) (γ := A.θ (j + 1)) (t := t)
    hj1 hj2.le (by linarith [A.gap_lt j]) hLpos ha hb (norm_nonneg x) hsle
  rw [← hxt] at hmem
  refine convexHull_min ?_ convex_polySet hmem
  rintro y (rfl | rfl | rfl)
  · exact zero_mem_polySet
  · exact vtx_mem_polySet j
  · exact vtx_mem_polySet (j + 1)
end HumanVerification.CauchyCrofton
