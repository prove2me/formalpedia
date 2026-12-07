-- Prove2me | solution 2 for Kirkman.z3_pred_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:29:32.960263+00:00
-- url     : https://prove2.me/submissions/77c39d92-7c1e-4b5c-aa11-5eecef7a5eaf

module
public import Mathlib
public import Definitions.hex_1f.hex_63.Def_KirkmanLib_SteinerOp
public import Definitions.hex_44.hex_e4.Def_KirkmanLib_Constructions
set_option autoImplicit true
@[expose] public section
public section
open Kirkman
theorem solution (i : ZMod 3) : i - 1 + 1 = i := by 
  ring
