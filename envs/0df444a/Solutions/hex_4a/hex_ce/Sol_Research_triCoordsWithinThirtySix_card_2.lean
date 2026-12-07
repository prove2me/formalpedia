-- Prove2me | solution 2 for Research.triCoordsWithinThirtySix_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:27:12.347532+00:00
-- url     : https://prove2.me/submissions/05dc2f65-5d50-4f61-b773-f68e88d6a245

module
public import Definitions.hex_51.hex_0b.Def_Research_TriangularShells
public import Definitions.hex_a3.hex_00.Def_Research_GlobalShellSix
set_option autoImplicit true
@[expose] public section
public section
open Research
set_option maxRecDepth 100000
attribute [local instance] Research.prodLexLinearOrder
theorem solution :
    triCoordsWithinThirtySix.card = 126 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
