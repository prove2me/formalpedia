-- Prove2me | solution 2 for QuadraticFloor.three_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:10:15.143484+00:00
-- url     : https://prove2.me/submissions/259b89b8-51e1-41ce-a896-fe2db43d8b38

module
public import Definitions.hex_64.hex_94.Def_QuadraticFloor_Corollaries
public import Definitions.hex_40.hex_1d.Def_QuadraticFloor_CoefficientFive
set_option autoImplicit true
@[expose] public section
public section
open QuadraticFloor
open Finset
theorem solution : ((3 : ℤ) : ZMod 5) ^ 2 = 2 ^ 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
