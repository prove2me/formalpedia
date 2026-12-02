-- Prove2me | solution 1 for SquareMaximality.Dual.rectangleDual_vertical_ends
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:18:39.538551+00:00
-- url     : https://prove2.me/submissions/96d6d67a-0f94-4d32-88ca-4504fe54bcd5

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
namespace SquareMaximality.Dual
theorem _root_.solution {r s : ℕ} (e : VerticalEdge r s) :
    (rectangleDual r s).ends (.vertical e) =
      s(verticalLeft e, verticalRight e) :=
  rfl
end SquareMaximality.Dual
