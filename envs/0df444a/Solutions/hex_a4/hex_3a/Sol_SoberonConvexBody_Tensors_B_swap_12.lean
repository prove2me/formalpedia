-- Prove2me | solution 1 for SoberonConvexBody.Tensors.B_swap_12
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:00:36.017417+00:00
-- url     : https://prove2.me/submissions/cd502f37-db19-40b1-9438-239614c30c53

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_c9.hex_28.Def_SoberonConvexBody_TensorMultilinear

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
namespace SoberonConvexBody.Tensors
theorem _root_.solution (w x y z : E4) :
    B w x y z = B x w y z := by
  unfold B nForm mForm
  ring
end SoberonConvexBody.Tensors
