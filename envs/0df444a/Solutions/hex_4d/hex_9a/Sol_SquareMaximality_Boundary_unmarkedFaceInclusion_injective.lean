-- Prove2me | solution 1 for SquareMaximality.Boundary.unmarkedFaceInclusion_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:46:49.368842+00:00
-- url     : https://prove2.me/submissions/fa178476-98b4-44eb-b6ad-38d8317f9ac5

import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk
namespace SquareMaximality.Boundary
theorem _root_.solution (R S : ℕ) (V : Finset LatticePoint) :
    Function.Injective (unmarkedFaceInclusion R S V) := by
  intro a b h
  exact Subtype.ext (congrArg
    (fun x : {q // q ∈ faceIndices R S} => x.1) h)
end SquareMaximality.Boundary
