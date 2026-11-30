-- Prove2me | solution 1 for SoberonConvexBody.Tensors.IsONFrame.toONBasis_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:02:21.233504+00:00
-- url     : https://prove2.me/submissions/f827871d-4acc-4eef-851e-cac5a1aa6a2a

import Definitions.hex_1a.hex_ee.Def_SoberonConvexBody_TensorParity
import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
attribute [local simp] SoberonConvexBody.Tensors.A_zero



set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open scoped BigOperators
open SoberonConvexBody.Tensors
namespace SoberonConvexBody.Tensors
namespace IsONFrame
theorem _root_.solution {q : Fin 4 -> E4}
    (hq : IsONFrame q) (i : Fin 4) : hq.toONBasis i = q i := by
  simp [IsONFrame.toONBasis]
end IsONFrame
end SoberonConvexBody.Tensors
