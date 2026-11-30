-- Prove2me | solution 1 for SoberonConvexBody.Tensors.three_mul_A0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:56:12.439139+00:00
-- url     : https://prove2.me/submissions/316901a3-9faf-43f2-9a99-f3ac4a2efc90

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
theorem _root_.solution (x y z : E4) :
    3 * A0 x y z =
      x₀(x) * mForm y z + x₀(y) * mForm x z + x₀(z) * mForm x y := by
  simp [A0]
  ring
end SoberonConvexBody.Tensors
