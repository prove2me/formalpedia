-- Prove2me | solution 2 for Research.triCoordsWithin_three_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:26:04.473544+00:00
-- url     : https://prove2.me/submissions/60032b6f-53a8-4e6c-a473-60917ee9a4b4

module
public import Definitions.hex_5b.hex_77.Def_Research_Basic
public import Definitions.hex_51.hex_0b.Def_Research_TriangularShells
set_option autoImplicit true
@[expose] public section
public section
open Research
theorem solution : (triCoordsWithin 3).card = 12 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
