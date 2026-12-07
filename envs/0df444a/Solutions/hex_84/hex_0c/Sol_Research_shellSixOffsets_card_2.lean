-- Prove2me | solution 2 for Research.shellSixOffsets_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:52.830818+00:00
-- url     : https://prove2.me/submissions/2d703f78-e999-4436-b19f-5a37e4ddb9f0

module
public import Definitions.hex_51.hex_0b.Def_Research_TriangularShells
public import Definitions.hex_a3.hex_00.Def_Research_GlobalShellSix
set_option autoImplicit true
@[expose] public section
public section
open Research
set_option maxRecDepth 100000
attribute [local instance] Research.prodLexLinearOrder
theorem solution : shellSixOffsets.card = 128 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
