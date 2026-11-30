-- Prove2me | solution 1 for inverse_mul_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:13:03.31506+00:00
-- url     : https://prove2.me/submissions/acf70d8c-caab-4284-9de2-ec5bb934d71b

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {W : E →L[ℂ] E}
omit [CompleteSpace E]
theorem _root_.solution (hW : IsUnit (1 - W)) : Ring.inverse (1 - W) * (1 - W) = 1 :=
  Ring.inverse_mul_cancel _ hW
