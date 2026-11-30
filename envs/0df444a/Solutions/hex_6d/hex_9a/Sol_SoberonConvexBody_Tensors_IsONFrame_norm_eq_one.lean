-- Prove2me | solution 1 for SoberonConvexBody.Tensors.IsONFrame.norm_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:00:39.711252+00:00
-- url     : https://prove2.me/submissions/e57f0b42-e12e-46ee-b582-34ed32299efa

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
namespace IsONFrame
theorem _root_.solution {q : Fin 4 → E4} (hq : IsONFrame q) (i : Fin 4) :
    ‖q i‖ = 1 := by
  have hi : inner ℝ (q i) (q i) = 1 := by simpa using hq i i
  rw [real_inner_self_eq_norm_sq] at hi
  nlinarith [norm_nonneg (q i)]
end IsONFrame
end SoberonConvexBody.Tensors
