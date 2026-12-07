-- Prove2me | solution 2 for QuadraticFloor.xi_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:28:36.749719+00:00
-- url     : https://prove2.me/submissions/a66652d3-19db-4deb-8721-31949b14c35d

module
public import Definitions.hex_64.hex_94.Def_QuadraticFloor_Corollaries
public import Definitions.hex_40.hex_1d.Def_QuadraticFloor_CoefficientFive
set_option autoImplicit true
@[expose] public section
public section
open QuadraticFloor
open Finset
theorem solution : xi 0 = 0 := by 
  first | rfl | exact map_zero _ | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | ring | omega
