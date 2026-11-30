-- Prove2me | solution 1 for SoberonConvexBody.BallCompactness.continuousAt_walsh
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:05:58.03906+00:00
-- url     : https://prove2.me/submissions/e91e0c05-ca24-41e2-bce0-26825964d68d

import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
import Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness
import Theorems.hex_7b.hex_e7.Thm_SoberonConvexBody_BallCompactness_cfg_param
import Theorems.hex_67.hex_bb.Thm_SoberonConvexBody_BallCompactness_continuousAt_closedSign
import Theorems.hex_1f.hex_d2.Thm_SoberonConvexBody_BallReflection_ae_inner_ne
import Theorems.hex_7e.hex_19.Thm_SoberonConvexBody_BallReflection_reflection_apply
import Theorems.hex_05.hex_e7.Thm_SoberonConvexBody_Cells_measurable_signCharacter
import Theorems.hex_60.hex_27.Thm_SoberonConvexBody_Cells_signCharacter_eq_prod
import Theorems.hex_fd.hex_e9.Thm_SoberonConvexBody_Ellipsoid_ambientCharacter_sphere
import Theorems.hex_fd.hex_3e.Thm_SoberonConvexBody_NearIdentity_equivalence_apply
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
import Theorems.hex_78.hex_0c.Thm_SoberonConvexBody_radialMeasure_zero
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


attribute [local simp] SoberonConvexBody.BallCompactness.cfg_param
section
noncomputable section
namespace SoberonConvexBody.BallCompactness
open Set MeasureTheory Filter
open scoped BigOperators Topology
open Tensors SphereGeometry BallLocal BallReflection
private theorem continuousAt_finProd {X J : Type*} [TopologicalSpace X]
    (s : Finset J) (f : J -> X -> Real) (x : X)
    (hf : ∀ j ∈ s, ContinuousAt (f j) x) :
    ContinuousAt (fun y => ∏ j ∈ s, f j y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : X => (1 : Real)) x)
  | @insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact (hf j (Finset.mem_insert_self _ _)).mul
      (ih (fun k hk => hf k (Finset.mem_insert_of_mem hk)))
end SoberonConvexBody.BallCompactness
end
end

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallCompactness
open Set MeasureTheory Filter
open scoped BigOperators Topology
open Tensors SphereGeometry BallLocal BallReflection
namespace SoberonConvexBody.BallCompactness
theorem _root_.solution (p : Param) (hp : UnitCfg (cfg p)) (I : Walsh4.Index) :
    ContinuousAt (fun p : Param => walsh ballMeasure (cfg p) I) p := by
  apply continuousAt_of_dominated
    (bound := fun _ : E4 => (1 : Real))
  · exact Filter.Eventually.of_forall (fun p =>
      (Cells.measurable_signCharacter (cfg p) I).aestronglyMeasurable)
  · exact Filter.Eventually.of_forall (fun p => Filter.Eventually.of_forall (fun x => by
      simp [Real.norm_eq_abs,Cells.signCharacter,Walsh4.abs_char]))
  · exact integrable_const _
  · have hae : ∀ᵐ x ∂ballMeasure, forall i : Fin 4, inner Real x (p.1 i) ≠ p.2 i := by
      apply ae_all_iff.mpr
      intro i
      apply ae_inner_ne
      intro hz
      have hh := hp i
      change norm (p.1 i)=1 at hh
      simp [hz] at hh
    filter_upwards [hae] with x hx
    have hfun : (fun p : Param => Cells.signCharacter (cfg p) I x) =
        (fun p => ∏ i ∈ I, closedSign (inner Real x (p.1 i)-p.2 i)) := by
      funext p
      simp [Cells.signCharacter_eq_prod,closedSign,cfg,sub_nonneg]
    rw [hfun]
    apply continuousAt_finProd
    intro i _
    have hc : Continuous (fun y : Param => inner Real x (y.1 i) - y.2 i) :=
      ((continuous_const.inner ((continuous_apply i).comp continuous_fst)).sub ((continuous_apply i).comp continuous_snd))
    exact ContinuousAt.comp (x := p) (continuousAt_closedSign (sub_ne_zero.mpr (hx i))) hc.continuousAt
end SoberonConvexBody.BallCompactness
