-- Prove2me | solution 1 for NRR.ConvexSubbody.exists_separating_unit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:15:05.460059+00:00
-- url     : https://prove2.me/submissions/7392b0db-25d8-479c-8b4c-22fd9a1a7c55

import Mathlib
import Definitions.hex_40.hex_81.Def_NRR_BodySpace_ConvexClosed
import Definitions.hex_c4.hex_e0.Def_NRR_BodySpace_MembershipStability
import Theorems.hex_63.hex_47.Thm_NRR_ConvexSubbody_body_carrier
import Theorems.hex_8c.hex_c7.Thm_NRR_ConvexSubbody_coe_to_set
import Theorems.hex_11.hex_36.Thm_NRR_ConvexSubbody_toNonemptyCompacts_carrier
import Theorems.hex_dc.hex_9b.Thm_NRR_Geometry_ConvexBody_closure_eq
import Theorems.hex_cd.hex_d2.Thm_NRR_Geometry_ConvexBody_coe_mk
import Theorems.hex_4c.hex_6a.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_carrier
import Theorems.hex_9f.hex_19.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_id
import Theorems.hex_64.hex_64.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_symm
import Theorems.hex_aa.hex_2e.Thm_NRR_Geometry_ConvexBody_mem_carrier
import Theorems.hex_81.hex_90.Thm_NRR_Geometry_ConvexBody_mem_coe
import Theorems.hex_e9.hex_a3.Thm_NRR_Geometry_ConvexBody_mem_imageLinearEquiv
import Theorems.hex_24.hex_54.Thm_NRR_Geometry_ConvexBody_mem_preimageLinearEquiv
import Theorems.hex_7e.hex_74.Thm_NRR_Geometry_ConvexBody_mem_scalePos
import Theorems.hex_54.hex_ae.Thm_NRR_Geometry_ConvexBody_preimageLinearEquiv_carrier
import Theorems.hex_d1.hex_97.Thm_NRR_Geometry_ConvexBody_scalePos_carrier
import Theorems.hex_58.hex_c1.Thm_NRR_Geometry_ConvexBody_scalePos_one
import Theorems.hex_c7.hex_0b.Thm_NRR_Geometry_ConvexBody_supportFunction_scalePos
import Theorems.hex_b9.hex_cb.Thm_NRR_Geometry_ConvexBody_supportFunction_smul_direction_of_nonneg
import Theorems.hex_60.hex_88.Thm_NRR_Geometry_ConvexBody_supportFunction_translate
import Theorems.hex_61.hex_b9.Thm_NRR_Geometry_ConvexBody_supportFunction_zero_direction
import Theorems.hex_e9.hex_5c.Thm_NRR_Geometry_ConvexBody_toMathlib_carrier
import Theorems.hex_a3.hex_85.Thm_NRR_Geometry_ConvexBody_widthFunction_def
import Theorems.hex_64.hex_2c.Thm_NRR_Geometry_ConvexBody_widthFunction_neg
import Theorems.hex_49.hex_5e.Thm_NRR_Geometry_ConvexBody_widthFunction_zero
import Theorems.hex_95.hex_d4.Thm_NRR_Geometry_circleVec_one_coord
import Theorems.hex_4f.hex_5c.Thm_NRR_Geometry_circleVec_zero_coord
import Theorems.hex_3a.hex_41.Thm_NRR_Geometry_norm_circleVec
import Theorems.hex_a8.hex_8f.Thm_NRR_SolidConvexBody_coe_ofConvexBody
attribute [local simp] NRR.ConvexSubbody.body_carrier
attribute [local simp] NRR.ConvexSubbody.coe_to_set
attribute [local simp] NRR.ConvexSubbody.toNonemptyCompacts_carrier
attribute [local simp] NRR.Geometry.ConvexBody.closure_eq
attribute [local simp] NRR.Geometry.ConvexBody.coe_mk
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_id
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_symm
attribute [local simp] NRR.Geometry.ConvexBody.mem_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_coe
attribute [local simp] NRR.Geometry.ConvexBody.mem_imageLinearEquiv
attribute [local simp] NRR.Geometry.ConvexBody.mem_preimageLinearEquiv
attribute [local simp] NRR.Geometry.ConvexBody.mem_scalePos
attribute [local simp] NRR.Geometry.ConvexBody.preimageLinearEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.scalePos_carrier
attribute [local simp] NRR.Geometry.ConvexBody.scalePos_one
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_scalePos
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_smul_direction_of_nonneg
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_translate
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_zero_direction
attribute [local simp] NRR.Geometry.ConvexBody.toMathlib_carrier
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_def
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_neg
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_zero
attribute [local simp] NRR.Geometry.circleVec_one_coord
attribute [local simp] NRR.Geometry.circleVec_zero_coord
attribute [local simp] NRR.Geometry.norm_circleVec
attribute [local simp] NRR.SolidConvexBody.coe_ofConvexBody



set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
namespace NRR.ConvexSubbody
theorem _root_.solution {D : Set Plane} (hconv : Convex ℝ D)
    (hcomp : IsCompact D) (hne : D.Nonempty) {x : Plane} (hx : x ∉ D) :
    ∃ u : Plane, ‖u‖ = 1 ∧ ∀ y ∈ D, ⟪y, u⟫ ≤ ⟪x, u⟫ := by
  obtain ⟨ p, hp, h ⟩ := hcomp.exists_infDist_eq_dist hne x;
  refine' ⟨ ‖x - p‖⁻¹ • ( x - p ), _, _ ⟩ <;> simp_all +decide [ norm_smul, dist_eq_norm' ];
  · rw [ inv_mul_cancel₀ ( norm_ne_zero_iff.mpr ( sub_ne_zero.mpr ( by aesop ) ) ) ];
  · -- By the variational inequality for the metric projection, we have ⟪x - p, y - p⟫ ≤ 0 for all y ∈ D.
    have h_var : ∀ y ∈ D, ⟪x - p, y - p⟫ ≤ 0 := by
      convert norm_eq_iInf_iff_real_inner_le_zero hconv hp |>.1 _ using 1;
      convert h.symm using 1;
      · rw [ norm_sub_rev ];
      · rw [ Metric.infDist_eq_iInf ];
        simp +decide only [dist_eq_norm];
    simp_all +decide [ inner_sub_left, inner_sub_right, inner_smul_right ];
    intro y hy; rw [ mul_le_mul_iff_right₀ ( inv_pos.mpr ( norm_pos_iff.mpr ( sub_ne_zero.mpr <| by aesop ) ) ) ] ; simp_all +decide [ real_inner_comm ] ;
    nlinarith [ h_var y hy, norm_nonneg ( x - p ), norm_sub_sq_real x p, real_inner_self_eq_norm_sq x, real_inner_self_eq_norm_sq p, real_inner_comm x p ]
end NRR.ConvexSubbody
