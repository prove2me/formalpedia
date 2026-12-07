-- Prove2me | solution 2 for AaronsonAmbainis.Bridge.chi_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:46:38.812076+00:00
-- url     : https://prove2.me/submissions/e2babed0-b4ae-433d-80b3-634fc73c5b3d

import Definitions.hex_a1.hex_fe.Def_AaronsonAmbainis_Statements
import Definitions.hex_45.hex_d7.Def_AaronsonAmbainis_Bridge_Basic
set_option autoImplicit true
open AaronsonAmbainis AaronsonAmbainis.Bridge
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [Fintype ι] [DecidableEq ι]
theorem solution (x : Cube ι) : chi (∅ : Finset ι) x = 1 := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
