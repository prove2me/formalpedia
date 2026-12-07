-- Prove2me | solution 2 for AaronsonAmbainis.Row.sgn_true
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:08:51.570347+00:00
-- url     : https://prove2.me/submissions/134c35c1-32c3-4e0a-a11f-535c22a8f32f

import Definitions.hex_9c.hex_a5.Def_AaronsonAmbainis_RowDefs
import Definitions.hex_32.hex_66.Def_AaronsonAmbainis_Row_Chi
set_option autoImplicit true
open AaronsonAmbainis
open AaronsonAmbainis.Row
open Finset
theorem solution : sgn true = -1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
