-- Prove2me | solution 1 for SoberonConvexBody.NearIdentity.exists_jacobian_neighborhood
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:53:38.025847+00:00
-- url     : https://prove2.me/submissions/956a032d-b60b-4e03-9c93-dbddf7f730bb

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity
import Theorems.hex_fd.hex_3e.Thm_SoberonConvexBody_NearIdentity_equivalence_apply
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
attribute [local simp] SoberonConvexBody.Tensors.A_zero
attribute [local simp] SoberonConvexBody.Tensors.IsONFrame.toONBasis_apply


attribute [local simp] SoberonConvexBody.NearIdentity.equivalence_apply

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open scoped BigOperators
open Tensors
open SoberonConvexBody.NearIdentity
namespace SoberonConvexBody.NearIdentity
theorem _root_.solution :
    ∃ eta : Real, 0 < eta ∧
      forall e : E4 ≃ₗ[Real] E4,
        norm (e.toContinuousLinearEquiv.toContinuousLinearMap -
          ContinuousLinearMap.id Real E4) < eta ->
        1/2 ≤ jacobian e ∧ jacobian e ≤ 2 := by
  have hc : ContinuousAt (fun f : E4 →L[Real] E4 => f.det)
      (ContinuousLinearMap.id Real E4) := ContinuousLinearMap.continuous_det.continuousAt
  obtain ⟨eta, heta, hclose⟩ :=
    (Metric.continuousAt_iff.mp hc) (1/2) (by norm_num)
  refine ⟨eta, heta, ?_⟩
  intro e he
  have hd : |LinearMap.det e.toLinearMap - 1| < 1/2 := by
    have h := hclose (x := e.toContinuousLinearEquiv.toContinuousLinearMap)
      (by simpa only [dist_eq_norm] using he)
    rw [Real.dist_eq] at h
    have hid : (ContinuousLinearMap.id Real E4).det = 1 := LinearMap.det_id
    have hcoe : (e.toContinuousLinearEquiv.toContinuousLinearMap).det = LinearMap.det e.toLinearMap := rfl
    rw [hid, hcoe] at h
    exact h
  have hdl : 0 < LinearMap.det e.toLinearMap := by have h := abs_lt.mp hd; linarith
  have hdu : LinearMap.det e.toLinearMap < 2 := by have h := abs_lt.mp hd; linarith
  have hdl2 : 1/2 < LinearMap.det e.toLinearMap := by have h := abs_lt.mp hd; linarith
  rw [jacobian, abs_of_pos (inv_pos.mpr hdl)]
  constructor
  · rw [show (1 / 2 : Real) = (2 : Real)⁻¹ by norm_num]
    exact (inv_le_inv₀ (by norm_num) hdl).mpr (by linarith)
  · rw [show (2 : Real) = (1 / 2 : Real)⁻¹ by norm_num]
    exact (inv_le_inv₀ hdl (by norm_num)).mpr (by linarith)
end SoberonConvexBody.NearIdentity
