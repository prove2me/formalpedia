-- Prove2me | solution 1 for SquareMaximality.Boundary.map_restrictToUnmarked_copy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:46:44.789512+00:00
-- url     : https://prove2.me/submissions/0044331a-ad94-406f-b602-5f21c009d51a

import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk
namespace SquareMaximality.Boundary
theorem _root_.solution {R S : ℕ} {V : Finset LatticePoint}
    {z w : {q // q ∈ faceIndices R S}}
    (p : (faceGraph (faceIndices R S)).Walk z w)
    (hall : ∀ u ∈ p.support, u.1 ∈ unmarkedFaces R S V) :
    ((restrictToUnmarked p hall).map (unmarkedFaceHom R S V)).copy
      (by apply Subtype.ext; rfl) (by apply Subtype.ext; rfl) = p := by
  apply SimpleGraph.Walk.support_injective
  rw [SimpleGraph.Walk.support_copy]
  exact support_map_restrictToUnmarked p hall
end SquareMaximality.Boundary
