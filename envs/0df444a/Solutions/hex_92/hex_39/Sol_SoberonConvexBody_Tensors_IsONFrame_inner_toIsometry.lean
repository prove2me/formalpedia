-- Prove2me | solution 1 for SoberonConvexBody.Tensors.IsONFrame.inner_toIsometry
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:03:08.098793+00:00
-- url     : https://prove2.me/submissions/d76575e7-9c69-4352-a634-5c050c6ae496

import Definitions.hex_1a.hex_ee.Def_SoberonConvexBody_TensorParity
import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
attribute [local simp] SoberonConvexBody.Tensors.A_zero


attribute [local simp] SoberonConvexBody.Tensors.IsONFrame.toONBasis_apply

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open scoped BigOperators
open SoberonConvexBody.Tensors
namespace SoberonConvexBody.Tensors
namespace IsONFrame
theorem _root_.solution {q : Fin 4 -> E4}
    (hq : IsONFrame q) (x : E4) (i : Fin 4) :
    inner Real (hq.toIsometry x) (q i) = x i := by
  have h := hq.toONBasis.repr_apply_apply (hq.toIsometry x) i
  have hh : x i = inner Real (q i) (hq.toIsometry x) := by
    simpa [IsONFrame.toIsometry] using h
  simpa only [real_inner_comm] using hh.symm
end IsONFrame
end SoberonConvexBody.Tensors
