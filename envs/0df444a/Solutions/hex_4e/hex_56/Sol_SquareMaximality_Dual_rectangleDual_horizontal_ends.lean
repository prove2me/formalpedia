-- Prove2me | solution 1 for SquareMaximality.Dual.rectangleDual_horizontal_ends
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:19:42.15762+00:00
-- url     : https://prove2.me/submissions/fac86379-5969-4c3c-9850-7f89f0e95549

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
namespace SquareMaximality.Dual
theorem _root_.solution {r s : ℕ} (e : HorizontalEdge r s) :
    (rectangleDual r s).ends (.horizontal e) =
      s(horizontalBelow e, horizontalAbove e) :=
  rfl
end SquareMaximality.Dual
