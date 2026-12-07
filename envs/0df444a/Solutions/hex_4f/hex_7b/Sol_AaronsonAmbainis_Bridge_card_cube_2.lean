-- Prove2me | solution 2 for AaronsonAmbainis.Bridge.card_cube
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:28:29.73266+00:00
-- url     : https://prove2.me/submissions/83890378-ab5c-4b1e-85d6-5af7fac4c1ef

import Definitions.hex_a1.hex_fe.Def_AaronsonAmbainis_Statements
import Definitions.hex_45.hex_d7.Def_AaronsonAmbainis_Bridge_Basic
set_option autoImplicit true
open AaronsonAmbainis AaronsonAmbainis.Bridge
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem solution : (Fintype.card (Cube ι) : ℝ) = 2 ^ Fintype.card ι := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
