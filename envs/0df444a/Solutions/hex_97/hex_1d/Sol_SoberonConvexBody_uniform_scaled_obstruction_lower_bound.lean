-- Prove2me | solution 1 for SoberonConvexBody.uniform_scaled_obstruction_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:12:43.075878+00:00
-- url     : https://prove2.me/submissions/ba8981c7-bb70-4bf0-b28d-28cd91908245

import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
import Definitions.hex_72.hex_73.Def_SoberonConvexBody_RadialLocalization
import Definitions.hex_88.hex_ba.Def_SoberonConvexBody_Geometry
import Theorems.hex_7b.hex_e7.Thm_SoberonConvexBody_BallCompactness_cfg_param
import Theorems.hex_7e.hex_19.Thm_SoberonConvexBody_BallReflection_reflection_apply
import Theorems.hex_fd.hex_e9.Thm_SoberonConvexBody_Ellipsoid_ambientCharacter_sphere
import Theorems.hex_fd.hex_3e.Thm_SoberonConvexBody_NearIdentity_equivalence_apply
import Theorems.hex_26.hex_3c.Thm_SoberonConvexBody_SphereGeometry_coordinateReflection_apply
import Theorems.hex_b6.hex_be.Thm_SoberonConvexBody_SphereGeometry_signChange_apply
import Theorems.hex_87.hex_93.Thm_SoberonConvexBody_SphereGeometry_sphere_coordinateReflection_apply
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_6d.hex_9a.Thm_SoberonConvexBody_Tensors_IsONFrame_norm_eq_one
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
import Theorems.hex_a2.hex_ca.Thm_SoberonConvexBody_Tensors_coordinateVector_apply
import Theorems.hex_77.hex_cb.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_left
import Theorems.hex_65.hex_26.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_right
import Theorems.hex_0d.hex_51.Thm_SoberonConvexBody_Tensors_norm_coordinateVector
import Theorems.hex_b0.hex_e1.Thm_SoberonConvexBody_Walsh4_abs_char
import Theorems.hex_4d.hex_75.Thm_SoberonConvexBody_Walsh4_charZ_empty
import Theorems.hex_2a.hex_38.Thm_SoberonConvexBody_Walsh4_char_empty
import Theorems.hex_bd.hex_12.Thm_SoberonConvexBody_Walsh4_transform_empty
import Theorems.hex_78.hex_0c.Thm_SoberonConvexBody_radialMeasure_zero
import Theorems.hex_9a.hex_9a.Thm_SoberonConvexBody_scaledObstruction_ne_zero
attribute [local simp] SoberonConvexBody.BallCompactness.cfg_param
attribute [local simp] SoberonConvexBody.BallReflection.reflection_apply
attribute [local simp] SoberonConvexBody.Ellipsoid.ambientCharacter_sphere
attribute [local simp] SoberonConvexBody.NearIdentity.equivalence_apply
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
theorem _root_.solution
    {tau : ℝ}
    (hnz : ∀ q : Fin 4 → E4,
      Tensors.IsONFrame q → Tensors.obstruction tau q ≠ 0) :
    ∃ m : ℝ, 0 < m ∧
      ∀ q : Fin 4 → E4, Tensors.IsONFrame q →
        m ≤ ‖scaledObstruction tau q‖ := by
  let S : Set (Fin 4 → E4) := {q | Tensors.IsONFrame q}
  let P : Set (Fin 4 → E4) :=
    Set.univ.pi (fun _ : Fin 4 => Metric.sphere (0 : E4) 1)
  have hP : IsCompact P := by
    dsimp [P]
    exact isCompact_univ_pi (fun _ => isCompact_sphere (0 : E4) 1)
  have hSclosed : IsClosed S := by
    dsimp [S, Tensors.IsONFrame]
    simp only [Set.setOf_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro j
    exact isClosed_eq (by fun_prop) (by fun_prop)
  have hSP : S ⊆ P := by
    intro q hq
    dsimp [S] at hq
    dsimp [P]
    rw [Set.mem_pi]
    intro i _
    have hnorm := hq.norm_eq_one i
    simpa [Metric.mem_sphere, dist_zero_right] using hnorm
  have hS : IsCompact S := hP.of_isClosed_subset hSclosed hSP
  have hcontScaled : Continuous (fun q : Fin 4 → E4 => ‖scaledObstruction tau q‖) := by
    unfold scaledObstruction Tensors.obstruction Tensors.A Tensors.A0 Tensors.C Tensors.B Tensors.nForm Tensors.mForm
    fun_prop
  have hpos : ∀ q ∈ S, 0 < ‖scaledObstruction tau q‖ := by
    intro q hq
    apply norm_pos_iff.mpr
    apply scaledObstruction_ne_zero
    exact hnz q hq
  rcases hS.exists_forall_le' hcontScaled.continuousOn hpos with
    ⟨m, hm, hmin⟩
  refine ⟨m, hm, ?_⟩
  intro q hq
  exact hmin q hq
end SoberonConvexBody
