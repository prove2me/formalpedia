-- Prove2me | solution 2 for Sabidussi.sum_choiceColor
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:31:03.103314+00:00
-- url     : https://prove2.me/submissions/2da2d4ee-2d9f-4809-889c-e29743f5fb2c

import Definitions.hex_5a.hex_56.Def_Sabidussi_Color
import Definitions.hex_d0.hex_85.Def_Sabidussi_LocalPattern
set_option autoImplicit true
open Sabidussi
open scoped BigOperators
theorem solution : ∑ c, choiceColor c = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
