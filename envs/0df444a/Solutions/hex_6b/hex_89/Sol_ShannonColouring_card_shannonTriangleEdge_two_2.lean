-- Prove2me | solution 2 for ShannonColouring.card_shannonTriangleEdge_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:14:41.345432+00:00
-- url     : https://prove2.me/submissions/bff2f6af-e55d-4363-b5e5-bf765ab13701

module
public import Definitions.hex_b9.hex_ac.Def_ShannonColouring_Shannon
public import Definitions.hex_85.hex_93.Def_ShannonColouring_Sharp
public import Definitions.hex_4a.hex_af.Def_ShannonColouring_Sanity
set_option autoImplicit true
@[expose] public section
public section
open ShannonColouring
theorem solution : Fintype.card (ShannonTriangleEdge 2) = 3 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
