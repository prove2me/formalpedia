-- Prove2me | solution 1 for SoberonConvexBody.Tensors.B_diag
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-29T23:24:27.411353+00:00
-- url     : https://prove2.me/submissions/4ad219bb-df9a-48bf-8b1a-adadf91e9b35

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Mathlib
import Mathlib.Tactic

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open SoberonConvexBody.Tensors
open scoped BigOperators
local notation "x₀(" x ")" => x (0 : Fin 4)
local notation "x₁(" x ")" => x (1 : Fin 4)
local notation "x₂(" x ")" => x (2 : Fin 4)
local notation "x₃(" x ")" => x (3 : Fin 4)
theorem _root_.solution (x : E4) :
    B x x x x = (nForm x x)^2  := by
  unfold SoberonConvexBody.Tensors.B
  ring

