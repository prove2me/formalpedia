-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.convex_emptyInterior_subset_affineLine
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:18:14.643291+00:00
-- url     : https://prove2.me/submissions/a9a959c1-ae92-43b1-a997-8955c9299e75

import Mathlib
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
import Definitions.hex_50.hex_73.Def_NRR_Geometry_ConvexBody_PositiveAreaInterior
import Theorems.hex_dc.hex_9b.Thm_NRR_Geometry_ConvexBody_closure_eq
import Theorems.hex_98.hex_db.Thm_NRR_Geometry_ConvexBody_coe_interHalfspace
import Theorems.hex_cd.hex_d2.Thm_NRR_Geometry_ConvexBody_coe_mk
import Theorems.hex_0d.hex_27.Thm_NRR_Geometry_ConvexBody_cutLowerClosed_carrier
import Theorems.hex_04.hex_89.Thm_NRR_Geometry_ConvexBody_cutUpperClosed_carrier
import Theorems.hex_01.hex_70.Thm_NRR_Geometry_ConvexBody_ext
import Theorems.hex_4c.hex_6a.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_carrier
import Theorems.hex_9f.hex_19.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_id
import Theorems.hex_64.hex_64.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_symm
import Theorems.hex_aa.hex_2e.Thm_NRR_Geometry_ConvexBody_mem_carrier
import Theorems.hex_81.hex_90.Thm_NRR_Geometry_ConvexBody_mem_coe
import Theorems.hex_bb.hex_b1.Thm_NRR_Geometry_ConvexBody_mem_cutLowerClosed
import Theorems.hex_3a.hex_33.Thm_NRR_Geometry_ConvexBody_mem_cutUpperClosed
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
import Theorems.hex_99.hex_83.Thm_NRR_Halfspace_mem_halfspace
import Theorems.hex_6a.hex_fc.Thm_NRR_Halfspace_of_eq_lowerClosedHalfspace
import Theorems.hex_a8.hex_8f.Thm_NRR_SolidConvexBody_coe_ofConvexBody
attribute [local ext] NRR.Geometry.ConvexBody.ext
attribute [local simp] NRR.Geometry.ConvexBody.closure_eq
attribute [local simp] NRR.Geometry.ConvexBody.coe_interHalfspace
attribute [local simp] NRR.Geometry.ConvexBody.coe_mk
attribute [local simp] NRR.Geometry.ConvexBody.cutLowerClosed_carrier
attribute [local simp] NRR.Geometry.ConvexBody.cutUpperClosed_carrier
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_id
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_symm
attribute [local simp] NRR.Geometry.ConvexBody.mem_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_coe
attribute [local simp] NRR.Geometry.ConvexBody.mem_cutLowerClosed
attribute [local simp] NRR.Geometry.ConvexBody.mem_cutUpperClosed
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
attribute [local simp] NRR.Halfspace.mem_halfspace
attribute [local simp] NRR.Halfspace.of_eq_lowerClosedHalfspace
attribute [local simp] NRR.SolidConvexBody.coe_ofConvexBody



set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open scoped RealInnerProductSpace
open MeasureTheory
open NRR NRR.Geometry NRR.Geometry.ConvexBody
namespace NRR.Geometry.ConvexBody
theorem _root_.solution
    {S : Set Plane}
    (hconv : Convex ℝ S)
    (hcomp : IsCompact S)
    (hint : interior S = ∅) :
    ∃ u : Plane, ∃ c : ℝ, u ≠ 0 ∧ S ⊆ {x : Plane | ⟪u, x⟫ = c} := by
  by_cases h_empty : S = ∅
  · exact ⟨EuclideanSpace.single 0 1, 0, ne_of_apply_ne (fun x => x 0) one_ne_zero,
      by simp +decide [h_empty]⟩
  · have h_affine_span : (affineSpan ℝ S) ≠ ⊤ := by
      have := hconv.interior_nonempty_iff_affineSpan_eq_top
      aesop
    -- The affine span is nonempty since `S` is nonempty.
    have h_affine_span_nonempty : (affineSpan ℝ S : Set Plane).Nonempty :=
      ⟨_, subset_affineSpan ℝ S (Classical.choose_spec (Set.nonempty_iff_ne_empty.mpr h_empty))⟩
    -- Hence the direction of the affine span is a proper submodule.
    have h_direction_ne_top : (affineSpan ℝ S).direction ≠ ⊤ := by
      contrapose! h_affine_span
      obtain ⟨x, hx⟩ := h_affine_span_nonempty
      ext y
      convert AffineSubspace.vadd_mem_of_mem_direction
        (h_affine_span.symm ▸ Submodule.mem_top : y - x ∈ (affineSpan ℝ S).direction) hx using 1
      simp
    -- A proper submodule has a nonzero vector in its orthogonal complement.
    obtain ⟨u, hu⟩ : ∃ u : Plane, u ≠ 0 ∧ ∀ w ∈ (affineSpan ℝ S).direction, ⟪w, u⟫ = 0 := by
      have h_orthogonal_complement : (affineSpan ℝ S).directionᗮ ≠ ⊥ :=
        fun h => h_direction_ne_top <| Submodule.orthogonal_eq_bot_iff.mp h
      obtain ⟨u, hu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h_orthogonal_complement
      exact ⟨u, hu.2, fun w hw => (Submodule.mem_orthogonal _ _).mp hu.1 w hw⟩
    refine ⟨u, ⟪u, Classical.choose h_affine_span_nonempty⟫, hu.1, fun x hx => ?_⟩
    have := hu.2 (x -ᵥ Classical.choose h_affine_span_nonempty) ?_
    · simp only [Set.mem_ofPred_eq]
      simp_all [inner_sub_left, sub_eq_zero, real_inner_comm]
    · exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hx)
        (Classical.choose_spec h_affine_span_nonempty)
end NRR.Geometry.ConvexBody
