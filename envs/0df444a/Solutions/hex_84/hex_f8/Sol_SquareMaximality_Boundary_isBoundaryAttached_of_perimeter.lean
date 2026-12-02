-- Prove2me | solution 1 for SquareMaximality.Boundary.isBoundaryAttached_of_perimeter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:29:48.39671+00:00
-- url     : https://prove2.me/submissions/7ce682ab-7c8f-4ee5-ad83-00444a672a7e

import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
namespace SquareMaximality.Boundary
theorem _root_.solution
    {R S : ℕ} {V : Finset LatticePoint} {p : LatticePoint}
    (hpV : p ∈ V) (hp : IsPerimeter R S p) :
    IsBoundaryAttached R S V p := by
  exact ⟨hpV, ⟨p, hpV⟩, hp, SimpleGraph.Reachable.refl _⟩
end SquareMaximality.Boundary
