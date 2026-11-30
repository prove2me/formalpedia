-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollarAssignmentReverse.reverseGlobalVector_mk
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:45:40.363012+00:00
-- url     : https://prove2.me/submissions/697d447f-91ed-40a2-bdd6-db225712cc12

import Definitions.hex_01.hex_b4.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarAssignmentCompose
import Definitions.hex_23.hex_d6.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarReverse
import Definitions.hex_b6.hex_13.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarAssignmentReverse

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollarAssignmentReverse
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ExplicitAffineRelativeCollarReverse
open ExplicitAffineRelativeCollarAssignmentCompose
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
variable {p N₀ N₁ M L : Nat}
variable {hp : Nat.Prime p}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollarAssignmentReverse
theorem _root_.solution
    (C : RelativeAffineCellSystem hp N₀ N₁ M L)
    (a : Assignment hp C)
    (s : CoverVertexSlot hp (reverseCells C)) :
    reverseGlobalVector C a (Quotient.mk _ s) =
      vectorValue hp C a (Quotient.mk _ (originalCoverVertex C s)) := by
  rfl
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollarAssignmentReverse
