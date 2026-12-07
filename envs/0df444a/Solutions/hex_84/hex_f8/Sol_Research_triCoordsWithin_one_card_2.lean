-- Prove2me | solution 2 for Research.triCoordsWithin_one_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:59.340206+00:00
-- url     : https://prove2.me/submissions/58201fc9-e58f-4f29-9511-50cf650da765

module
public import Definitions.hex_5b.hex_77.Def_Research_Basic
public import Definitions.hex_51.hex_0b.Def_Research_TriangularShells
set_option autoImplicit true
@[expose] public section
public section
open Research
theorem solution : (triCoordsWithin 1).card = 6 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
