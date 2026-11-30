-- Prove2me | solution 1 for SoberonConvexBody.Tensors.A_add_3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:59:02.072043+00:00
-- url     : https://prove2.me/submissions/8a876f25-b26d-432d-a9ce-1f051ca82de3

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_c9.hex_28.Def_SoberonConvexBody_TensorMultilinear
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
attribute [local simp] SoberonConvexBody.Tensors.A_zero



set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
namespace SoberonConvexBody.Tensors
theorem _root_.solution (tau : Real) (x y z v : E4) :
    A tau x y (z + v) = A tau x y z + A tau x y v := by
  simp only [A, A0, C, mForm, PiLp.add_apply]
  ring
end SoberonConvexBody.Tensors
