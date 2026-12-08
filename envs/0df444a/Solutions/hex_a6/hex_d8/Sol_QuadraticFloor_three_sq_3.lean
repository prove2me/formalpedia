-- Prove2me | solution 3 for QuadraticFloor.three_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:14:34.139086+00:00
-- url     : https://prove2.me/submissions/3b6fd3de-f341-4ac9-8e7f-a02995fd9bd4

module
public import Definitions.hex_64.hex_94.Def_QuadraticFloor_Corollaries
public import Definitions.hex_40.hex_1d.Def_QuadraticFloor_CoefficientFive
set_option autoImplicit true
@[expose] public section
public section
open QuadraticFloor
open Finset
theorem solution : ((3 : ℤ) : ZMod 5) ^ 2 = 2 ^ 2 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold ZMod; first | rfl | omega | ring | norm_num | simp_all | grind)
