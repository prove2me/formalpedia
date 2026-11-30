-- Prove2me | solution 1 for NRR.ConvexSubbody.abs_supportFunction_sub_le_hausdorffDist_mul_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:49:45.234499+00:00
-- url     : https://prove2.me/submissions/578f9453-d66f-42cf-bf3f-b12644e387c9

import Mathlib
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_83.hex_7c.Def_NRR_BodySpace_SupportWidthContinuity
import Theorems.hex_92.hex_1e.Thm_NRR_ConvexSubbody_exists_supportPoint
import Theorems.hex_29.hex_22.Thm_NRR_ConvexSubbody_inner_le_supportFunction
import Theorems.hex_7c.hex_42.Thm_NRR_ConvexSubbody_widthFunction_def
import Theorems.hex_7f.hex_15.Thm_NRR_BodySpace_toGeometryConvexBody_area
import Theorems.hex_f3.hex_40.Thm_NRR_BodySpace_toGeometryConvexBody_carrier
import Theorems.hex_63.hex_47.Thm_NRR_ConvexSubbody_body_carrier
import Theorems.hex_8c.hex_c7.Thm_NRR_ConvexSubbody_coe_to_set
import Theorems.hex_e3.hex_a7.Thm_NRR_ConvexSubbody_isCompact
import Theorems.hex_7b.hex_39.Thm_NRR_ConvexSubbody_nonempty
import Theorems.hex_11.hex_36.Thm_NRR_ConvexSubbody_toNonemptyCompacts_carrier
import Theorems.hex_dc.hex_9b.Thm_NRR_Geometry_ConvexBody_closure_eq
import Theorems.hex_98.hex_db.Thm_NRR_Geometry_ConvexBody_coe_interHalfspace
import Theorems.hex_cd.hex_d2.Thm_NRR_Geometry_ConvexBody_coe_mk
import Theorems.hex_0d.hex_27.Thm_NRR_Geometry_ConvexBody_cutLowerClosed_carrier
import Theorems.hex_04.hex_89.Thm_NRR_Geometry_ConvexBody_cutUpperClosed_carrier
import Theorems.hex_c3.hex_b5.Thm_NRR_Geometry_ConvexBody_exists_supportPoint
import Theorems.hex_4c.hex_6a.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_carrier
import Theorems.hex_9f.hex_19.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_id
import Theorems.hex_64.hex_64.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_symm
import Theorems.hex_ba.hex_60.Thm_NRR_Geometry_ConvexBody_imageLinearIsometryEquiv_carrier
import Theorems.hex_93.hex_a8.Thm_NRR_Geometry_ConvexBody_inner_le_supportFunction
import Theorems.hex_60.hex_ab.Thm_NRR_Geometry_ConvexBody_isBounded
import Theorems.hex_66.hex_49.Thm_NRR_Geometry_ConvexBody_isCompact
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
import Theorems.hex_73.hex_b8.Thm_NRR_Geometry_ConvexBody_nonempty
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
theorem _root_.solution
    (C D : ConvexSubbody K) (u : Plane) :
    |C.supportFunction u - D.supportFunction u| ≤
      Metric.hausdorffDist (C.body : Set Plane) (D.body : Set Plane) * ‖u‖ := by
  have hbdd : Bornology.IsBounded (C.body : Set Plane) ∧ Bornology.IsBounded (D.body : Set Plane) :=
    ⟨C.isCompact.isBounded, D.isCompact.isBounded⟩
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · obtain ⟨x, hx, hx'⟩ := exists_supportPoint C u
    obtain ⟨y, hy, hy'⟩ : ∃ y ∈ (D.body : Set Plane),
        dist x y = Metric.infDist x (D.body : Set Plane) := by
      have := D.isCompact.exists_infDist_eq_dist D.nonempty x; aesop
    have hdist : Metric.infDist x (D.body : Set Plane) ≤
        Metric.hausdorffDist (C.body : Set Plane) (D.body : Set Plane) :=
      Metric.infDist_le_hausdorffDist_of_mem hx
        (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded C.nonempty D.nonempty hbdd.1 hbdd.2)
    have hin : (inner ℝ (x - y) u : ℝ) ≤ ‖x - y‖ * ‖u‖ := real_inner_le_norm _ _
    rw [hx']
    have h2 : (inner ℝ y u : ℝ) ≤ D.supportFunction u := inner_le_supportFunction D hy
    have heq : (inner ℝ x u : ℝ) - (inner ℝ y u : ℝ) = (inner ℝ (x - y) u : ℝ) := by
      rw [inner_sub_left]
    nlinarith [hin, h2, hdist, norm_nonneg u, dist_eq_norm x y ▸ hy']
  · obtain ⟨x, hx, hx'⟩ := exists_supportPoint D u
    obtain ⟨y, hy, hy'⟩ : ∃ y ∈ (C.body : Set Plane),
        dist x y = Metric.infDist x (C.body : Set Plane) := by
      have := C.isCompact.exists_infDist_eq_dist C.nonempty x; aesop
    have hdist : Metric.infDist x (C.body : Set Plane) ≤
        Metric.hausdorffDist (D.body : Set Plane) (C.body : Set Plane) :=
      Metric.infDist_le_hausdorffDist_of_mem hx
        (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded D.nonempty C.nonempty hbdd.2 hbdd.1)
    have hin : (inner ℝ (x - y) u : ℝ) ≤ ‖x - y‖ * ‖u‖ := real_inner_le_norm _ _
    rw [hx', Metric.hausdorffDist_comm]
    have h2 : (inner ℝ y u : ℝ) ≤ C.supportFunction u := inner_le_supportFunction C hy
    have heq : (inner ℝ x u : ℝ) - (inner ℝ y u : ℝ) = (inner ℝ (x - y) u : ℝ) := by
      rw [inner_sub_left]
    nlinarith [hin, h2, hdist, norm_nonneg u, dist_eq_norm x y ▸ hy']
end NRR.ConvexSubbody
