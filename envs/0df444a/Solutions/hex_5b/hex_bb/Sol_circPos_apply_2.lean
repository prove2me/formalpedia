-- Prove2me | solution 2 for circPos_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:56:34.875113+00:00
-- url     : https://prove2.me/submissions/76e9d329-9dcf-4e88-9e2d-7f0792bc3f89

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex
theorem solution (g : CircFun) (n : ℕ) : circPos g n = circCoeff ((n : ℤ) + 1) g := by 
  rfl
