-- Prove2me | solution 2 for LatinQuarter.Textbook.cyclicSquare_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:07:16.126147+00:00
-- url     : https://prove2.me/submissions/a040b63a-8ce5-4002-b66e-6929b43f7b3b

module
public import Mathlib.SetTheory.Cardinal.Finite
public import Definitions.hex_d8.hex_3f.Def_LeanPool_LatinQuarter_Main
public import Definitions.hex_74.hex_19.Def_LeanPool_LatinQuarter_Parity
public import Definitions.hex_6a.hex_2f.Def_LeanPool_LatinQuarter_Textbook
set_option autoImplicit true
@[expose] public section
public section
open LatinQuarter LatinQuarter.Textbook
theorem solution (n : ℕ) : cyclicSquare n = cyclic n := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
