-- Prove2me | solution 2 for Research.triCoordsWithin_nine_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:26:04.063399+00:00
-- url     : https://prove2.me/submissions/e337976f-4a02-47b8-bea5-6ed88708be34

module
public import Definitions.hex_5b.hex_77.Def_Research_Basic
public import Definitions.hex_51.hex_0b.Def_Research_TriangularShells
set_option autoImplicit true
@[expose] public section
public section
open Research
theorem solution : (triCoordsWithin 9).card = 36 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
