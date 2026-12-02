-- Prove2me | solution 1 for SquareMaximality.squareLattice_adj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:57:49.8565+00:00
-- url     : https://prove2.me/submissions/7e195326-6cef-4195-ad93-5f32ed0b4659

import Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry
import Definitions.hex_9e.hex_d0.Def_SquareMaximality_Graph

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
namespace SquareMaximality
theorem _root_.solution (p q : Point) :
    squareLattice.Adj p q ↔ manhattanDist p q = 1 :=
  Iff.rfl
end SquareMaximality
