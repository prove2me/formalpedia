-- Prove2me | solution 2 for SoberonConvexBody.Tensors.B_diag
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:40:45.446184+00:00
-- url     : https://prove2.me/submissions/965c0dc2-e057-498e-a59a-9e190bbb3b4f

import Mathlib
import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open SoberonConvexBody.Tensors
open scoped BigOperators
local notation "x₀(" x ")" => x (0 : Fin 4)
local notation "x₁(" x ")" => x (1 : Fin 4)
local notation "x₂(" x ")" => x (2 : Fin 4)
local notation "x₃(" x ")" => x (3 : Fin 4)
namespace SoberonConvexBody.Tensors
theorem _root_.solution (x : E4) :
    B x x x x = (nForm x x)^2 := by
  simp [B]
  ring
end SoberonConvexBody.Tensors
