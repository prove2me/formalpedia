-- Prove2me | solution 1 for SoberonConvexBody.Tensors.B_swap_23
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:00:36.449399+00:00
-- url     : https://prove2.me/submissions/9fb6270a-8e13-4141-8906-7b43b2d8f200

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_c9.hex_28.Def_SoberonConvexBody_TensorMultilinear

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
namespace SoberonConvexBody.Tensors
theorem _root_.solution (w x y z : E4) :
    B w x y z = B w y x z := by
  unfold B nForm mForm
  ring
end SoberonConvexBody.Tensors
