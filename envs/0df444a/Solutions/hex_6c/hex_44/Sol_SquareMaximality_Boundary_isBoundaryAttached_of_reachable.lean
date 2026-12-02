-- Prove2me | solution 1 for SquareMaximality.Boundary.isBoundaryAttached_of_reachable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:22:23.479724+00:00
-- url     : https://prove2.me/submissions/22ecb4e7-0d89-4e77-a069-5358784acba3

import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
namespace SquareMaximality.Boundary
theorem _root_.solution
    {R S : ℕ} {V : Finset LatticePoint}
    {p q : {z // z ∈ V}}
    (hp : IsBoundaryAttached R S V p.1)
    (hpq : (kingGraph V).Reachable p q) :
    IsBoundaryAttached R S V q.1 := by
  rcases hp with ⟨_hpV, z, hzPerim, hpz⟩
  exact ⟨q.2, z, hzPerim, hpq.symm.trans hpz⟩
end SquareMaximality.Boundary
