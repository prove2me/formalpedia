-- Prove2me | solution 1 for SoberonConvexBody.Tensors.C_diag
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:03:20.150754+00:00
-- url     : https://prove2.me/submissions/e30cb3fa-5b4d-48a0-ab00-e91eef0a28a4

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
    C x x x = 6 * x₁(x) * x₂(x) * x₃(x) := by
  simp [C]
  ring
end SoberonConvexBody.Tensors
