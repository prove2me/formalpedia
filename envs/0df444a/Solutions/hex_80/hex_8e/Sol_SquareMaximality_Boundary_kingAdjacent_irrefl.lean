-- Prove2me | solution 1 for SquareMaximality.Boundary.kingAdjacent_irrefl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:33:03.263209+00:00
-- url     : https://prove2.me/submissions/db020a8f-a7bc-4578-a1fc-0af7a2552ff0

import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
namespace SquareMaximality.Boundary
theorem _root_.solution : Std.Irrefl KingAdjacent := by
  constructor
  intro p h
  exact h.1 rfl
end SquareMaximality.Boundary
