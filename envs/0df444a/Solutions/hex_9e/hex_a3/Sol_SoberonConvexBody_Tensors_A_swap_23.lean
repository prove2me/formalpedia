-- Prove2me | solution 1 for SoberonConvexBody.Tensors.A_swap_23
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:59:48.099795+00:00
-- url     : https://prove2.me/submissions/3bf8184c-9b43-4600-8ca1-3040ee17c921

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_c9.hex_28.Def_SoberonConvexBody_TensorMultilinear

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
namespace SoberonConvexBody.Tensors
theorem _root_.solution (tau : Real) (x y z : E4) :
    A tau x y z = A tau x z y := by
  unfold A A0 C mForm
  ring
end SoberonConvexBody.Tensors
