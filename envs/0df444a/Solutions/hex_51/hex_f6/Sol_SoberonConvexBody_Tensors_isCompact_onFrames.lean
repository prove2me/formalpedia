-- Prove2me | solution 1 for SoberonConvexBody.Tensors.isCompact_onFrames
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:39:46.183401+00:00
-- url     : https://prove2.me/submissions/32cd43ce-3415-473d-ac6c-f937af80e772

import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_6d.hex_9a.Thm_SoberonConvexBody_Tensors_IsONFrame_norm_eq_one
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
import Theorems.hex_a2.hex_ca.Thm_SoberonConvexBody_Tensors_coordinateVector_apply
import Theorems.hex_77.hex_cb.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_left
import Theorems.hex_65.hex_26.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_right
import Theorems.hex_0d.hex_51.Thm_SoberonConvexBody_Tensors_norm_coordinateVector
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
namespace SoberonConvexBody.Tensors
theorem _root_.solution : IsCompact {q : Fin 4 -> E4 | IsONFrame q} := by
  let P : Set (Fin 4 -> E4) := Set.univ.pi (fun _ => Metric.sphere (0 : E4) 1)
  have hP : IsCompact P := isCompact_univ_pi (fun _ => isCompact_sphere (0 : E4) 1)
  have hclosed : IsClosed {q : Fin 4 -> E4 | IsONFrame q} := by
    unfold IsONFrame
    simp only [Set.setOf_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro j
    exact isClosed_eq (by fun_prop) (by fun_prop)
  apply hP.of_isClosed_subset hclosed
  intro q hq
  change q ∈ Set.univ.pi (fun _ => Metric.sphere (0 : E4) 1)
  rw [Set.mem_pi]
  intro i _
  simpa [Metric.mem_sphere, dist_zero_right] using hq.norm_eq_one i
end SoberonConvexBody.Tensors
