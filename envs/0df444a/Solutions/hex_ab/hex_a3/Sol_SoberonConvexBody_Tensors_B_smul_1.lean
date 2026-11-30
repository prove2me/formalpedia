-- Prove2me | solution 1 for SoberonConvexBody.Tensors.B_smul_1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:59:48.968247+00:00
-- url     : https://prove2.me/submissions/e7ee94e5-1aa6-42e5-a480-defa54eef6c1

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_c9.hex_28.Def_SoberonConvexBody_TensorMultilinear
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
attribute [local simp] SoberonConvexBody.Tensors.A_zero



set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
namespace SoberonConvexBody.Tensors
theorem _root_.solution (a : Real) (w x y z : E4) :
    B (a • w) x y z = a * B w x y z := by
  simp only [B, nForm, mForm, PiLp.smul_apply, smul_eq_mul]
  ring
end SoberonConvexBody.Tensors
