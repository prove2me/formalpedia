-- Prove2me | solution 1 for SquareMaximality.Boundary.wordOfFaceWalk_vector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:46:34.241547+00:00
-- url     : https://prove2.me/submissions/aa19706e-f3c9-4895-bcbe-f300fb17f041

import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk
namespace SquareMaximality.Boundary
theorem _root_.solution {U : Finset LatticePoint}
    {z w : {p // p ∈ U}} (p : (faceGraph U).Walk z w)
    (i : Fin p.length) :
    (wordOfFaceWalk p i).vector =
      latticePointToPoint (p.getVert (i.1 + 1)).1 -
        latticePointToPoint (p.getVert i).1 := by
  exact stepOfAdjacent_vector _ _ _
end SquareMaximality.Boundary
