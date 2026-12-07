-- Prove2me | solution 2 for AaronsonAmbainis.Level.card_cube
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:30:08.849964+00:00
-- url     : https://prove2.me/submissions/f190f4ba-e538-4206-81a6-a25987c6889c

import Definitions.hex_e7.hex_86.Def_AaronsonAmbainis_TwoSided_Basic
import Definitions.hex_11.hex_5a.Def_AaronsonAmbainis_Level_Basic
import Theorems.hex_f8.hex_f5.Thm_AaronsonAmbainis_card_cube

set_option autoImplicit true
open AaronsonAmbainis
open AaronsonAmbainis.Level
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem solution : ((Fintype.card (Cube ι) : ℕ) : ℝ) = 2 ^ Fintype.card ι := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
