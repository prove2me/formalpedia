-- Prove2me | solution 1 for SoberonConvexBody.Tensors.B_add_4
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:59:58.137286+00:00
-- url     : https://prove2.me/submissions/692d3553-574b-46c1-8c42-0f17cc495a5a

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_c9.hex_28.Def_SoberonConvexBody_TensorMultilinear
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
attribute [local simp] SoberonConvexBody.Tensors.A_zero



set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
namespace SoberonConvexBody.Tensors
theorem _root_.solution (w x y z v : E4) :
    B w x y (z + v) = B w x y z + B w x y v := by
  simp only [B, nForm, mForm, PiLp.add_apply]
  ring
end SoberonConvexBody.Tensors
