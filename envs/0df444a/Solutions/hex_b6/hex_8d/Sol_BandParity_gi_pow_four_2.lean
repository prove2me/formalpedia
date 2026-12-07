-- Prove2me | solution 2 for BandParity.gi_pow_four
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:15.297076+00:00
-- url     : https://prove2.me/submissions/320a7d66-fee7-4eb5-bca9-c812c96fd968

module
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Definitions.hex_60.hex_c5.Def_BandParity_Basic
set_option autoImplicit true
@[expose] public section
public section
open BandParity
theorem solution : gi ^ 4 = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
