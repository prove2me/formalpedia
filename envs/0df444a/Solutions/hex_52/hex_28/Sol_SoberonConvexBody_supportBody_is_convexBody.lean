-- Prove2me | solution 1 for SoberonConvexBody.supportBody_is_convexBody
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:10:37.511694+00:00
-- url     : https://prove2.me/submissions/c4863588-4435-4e62-8120-0ce428226576

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
import Definitions.hex_2e.hex_23.Def_SoberonConvexBody_FrameGeometry
import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Theorems.hex_78.hex_0c.Thm_SoberonConvexBody_radialMeasure_zero
import Theorems.hex_77.hex_13.Thm_SoberonConvexBody_angularPerturbation_bounded_on_sphere
import Theorems.hex_52.hex_c9.Thm_SoberonConvexBody_supportBody_convex
import Theorems.hex_69.hex_9a.Thm_SoberonConvexBody_supportBody_isClosed
import Theorems.hex_4b.hex_d1.Thm_SoberonConvexBody_supportBody_ball_sandwich
import Theorems.hex_26.hex_3c.Thm_SoberonConvexBody_SphereGeometry_coordinateReflection_apply
import Theorems.hex_b6.hex_be.Thm_SoberonConvexBody_SphereGeometry_signChange_apply
import Theorems.hex_87.hex_93.Thm_SoberonConvexBody_SphereGeometry_sphere_coordinateReflection_apply
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
import Theorems.hex_a2.hex_ca.Thm_SoberonConvexBody_Tensors_coordinateVector_apply
import Theorems.hex_77.hex_cb.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_left
import Theorems.hex_65.hex_26.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_right
import Theorems.hex_0d.hex_51.Thm_SoberonConvexBody_Tensors_norm_coordinateVector
import Theorems.hex_b0.hex_e1.Thm_SoberonConvexBody_Walsh4_abs_char
import Theorems.hex_4d.hex_75.Thm_SoberonConvexBody_Walsh4_charZ_empty
import Theorems.hex_2a.hex_38.Thm_SoberonConvexBody_Walsh4_char_empty
import Theorems.hex_bd.hex_12.Thm_SoberonConvexBody_Walsh4_transform_empty
attribute [local simp] SoberonConvexBody.SphereGeometry.coordinateReflection_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.signChange_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.sphere_coordinateReflection_apply
attribute [local simp] SoberonConvexBody.Tensors.A_zero
attribute [local simp] SoberonConvexBody.Tensors.IsONFrame.toONBasis_apply
attribute [local simp] SoberonConvexBody.Tensors.coordinateVector_apply
attribute [local simp] SoberonConvexBody.Tensors.inner_coordinateVector_left
attribute [local simp] SoberonConvexBody.Tensors.inner_coordinateVector_right
attribute [local simp] SoberonConvexBody.Tensors.norm_coordinateVector
attribute [local simp] SoberonConvexBody.Walsh4.abs_char
attribute [local simp] SoberonConvexBody.Walsh4.charZ_empty
attribute [local simp] SoberonConvexBody.Walsh4.char_empty
attribute [local simp] SoberonConvexBody.Walsh4.transform_empty


attribute [local simp] SoberonConvexBody.radialMeasure_zero

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
namespace SoberonConvexBody
theorem _root_.solution (tau : ℝ) :
    ∃ eps0 : ℝ, 0 < eps0 ∧
      ∀ eps, |eps| < eps0 →
        ∃ K : ConvexBody E4,
          (K : Set E4) = supportBody tau eps ∧
          (interior (K : Set E4)).Nonempty := by
  rcases angularPerturbation_bounded_on_sphere tau with ⟨M, hM, hbound⟩
  let eps0 : ℝ := 2 / M
  have heps0 : 0 < eps0 := by
    dsimp [eps0]
    positivity
  refine ⟨eps0, heps0, ?_⟩
  intro eps heps
  have hr : 0 < 1 - |eps| * M / 4 := by
    have hmul : |eps| * M < 2 := by
      have := mul_lt_mul_of_pos_right heps hM
      dsimp [eps0] at this
      field_simp [ne_of_gt hM] at this
      linarith
    linarith
  have hsand := supportBody_ball_sandwich (tau := tau) (eps := eps)
    (M := M) (le_of_lt hM) hbound
  have hclosed : IsClosed (supportBody tau eps) := supportBody_isClosed tau eps
  have hbounded : Bornology.IsBounded (supportBody tau eps) := by
    exact Metric.isBounded_closedBall.subset hsand.2
  have hcompact : IsCompact (supportBody tau eps) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hbounded⟩
  have hzero : (0 : E4) ∈ supportBody tau eps := by
    apply hsand.1
    simp [Metric.mem_closedBall, le_of_lt hr]
  let K : ConvexBody E4 :=
    { carrier := supportBody tau eps
      convex' := supportBody_convex tau eps
      isCompact' := hcompact
      nonempty' := ⟨0, hzero⟩ }
  have hinterior : (interior (K : Set E4)).Nonempty := by
    have hball : Metric.ball (0 : E4) (1 - |eps| * M / 4) ⊆
        supportBody tau eps := by
      intro x hx
      apply hsand.1
      exact Metric.ball_subset_closedBall hx
    have hopen : IsOpen (Metric.ball (0 : E4) (1 - |eps| * M / 4)) :=
      Metric.isOpen_ball
    have hinto : Metric.ball (0 : E4) (1 - |eps| * M / 4) ⊆
        interior (supportBody tau eps) := interior_maximal hball hopen
    refine ⟨0, ?_⟩
    change (0 : E4) ∈ interior (supportBody tau eps)
    apply hinto
    simpa [Metric.mem_ball] using hr
  refine ⟨K, ?_, ?_⟩
  · rfl
  · exact hinterior
end SoberonConvexBody
