-- Prove2me | solution 2 for Kirkman.z3_succ_pred
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:29:32.872089+00:00
-- url     : https://prove2.me/submissions/673feff3-46a0-4f97-b3de-c738bfd3e248

module
public import Mathlib
public import Definitions.hex_1f.hex_63.Def_KirkmanLib_SteinerOp
public import Definitions.hex_44.hex_e4.Def_KirkmanLib_Constructions
set_option autoImplicit true
@[expose] public section
public section
open Kirkman
theorem solution (i : ZMod 3) : i + 1 - 1 = i := by 
  ring
