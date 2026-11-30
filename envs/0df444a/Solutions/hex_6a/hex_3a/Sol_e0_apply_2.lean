-- Prove2me | solution 2 for e0_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:21:50.258542+00:00
-- url     : https://prove2.me/submissions/26ccfbb9-910f-4f9d-a78d-f259e57df28e

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex
theorem _root_.solution (n : ℕ) : e0 n = if n = 0 then 1 else 0 := by
  simp only [e0, lp.single_apply, Pi.single_apply]
