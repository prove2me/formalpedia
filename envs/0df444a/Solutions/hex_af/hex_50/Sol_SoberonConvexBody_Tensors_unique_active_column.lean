-- Prove2me | solution 1 for SoberonConvexBody.Tensors.unique_active_column
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:39:24.234461+00:00
-- url     : https://prove2.me/submissions/90c750f8-2968-4297-86fa-5d578f4b25c9

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
import Theorems.hex_77.hex_cb.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_left
import Theorems.hex_65.hex_26.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_right
import Theorems.hex_0d.hex_51.Thm_SoberonConvexBody_Tensors_norm_coordinateVector
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
import Theorems.hex_a2.hex_ca.Thm_SoberonConvexBody_Tensors_coordinateVector_apply
attribute [local simp] SoberonConvexBody.Tensors.A_zero
attribute [local simp] SoberonConvexBody.Tensors.IsONFrame.toONBasis_apply
attribute [local simp] SoberonConvexBody.Tensors.coordinateVector_apply


attribute [local simp] SoberonConvexBody.Tensors.inner_coordinateVector_left
attribute [local simp] SoberonConvexBody.Tensors.inner_coordinateVector_right
attribute [local simp] SoberonConvexBody.Tensors.norm_coordinateVector

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SoberonConvexBody.Tensors
theorem _root_.solution (q : Fin 4 -> E4) (hq : IsONFrame q)
    (j : Fin 4) (hinactive : forall i, i ≠ j -> q i 0 = 0) :
    q j = q j 0 • coordinateVector 0 ∧ (q j 0)^2 = 1 := by
  have hexp : (∑ i : Fin 4, q i 0 • q i) = coordinateVector 0 := by
    simpa using hq.toONBasis.sum_repr' (coordinateVector 0)
  have hsingle : (∑ i : Fin 4, q i 0 • q i) = q j 0 • q j := by
    apply Finset.sum_eq_single j
    · intro i _ hij
      simp [hinactive i hij]
    · simp
  rw [hsingle] at hexp
  have hsq : (q j 0)^2 = 1 := by
    have h := congrArg (fun v : E4 => v 0) hexp
    simpa [PiLp.smul_apply, smul_eq_mul, pow_two] using h
  refine ⟨?_, hsq⟩
  calc
    q j = (q j 0 * q j 0) • q j := by rw [← pow_two, hsq, one_smul]
    _ = q j 0 • (q j 0 • q j) := by rw [smul_smul]
    _ = q j 0 • coordinateVector 0 := by rw [hexp]
end SoberonConvexBody.Tensors
