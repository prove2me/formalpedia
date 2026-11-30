-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepEndpoints.upperOccurrence_facetSignature
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:22:46.861626+00:00
-- url     : https://prove2.me/submissions/dac63b82-4ae1-49a5-ad8d-d7d314480a58

import Definitions.hex_7e.hex_95.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionOneStepCells
import Definitions.hex_dc.hex_4e.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointFaceRefinement
import Definitions.hex_9f.hex_c9.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionOneStepEndpoints
import Theorems.hex_7a.hex_47.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RelativeSubdivisionOneStepEndpoints_upperOccurrenceBase_facetSignature

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepEndpoints
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open ExplicitAffineRelativeCollar
open EndpointFaceRefinement
open RefinedAffineMap
open EquivariantPrismVertexParameters
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepEndpoints
theorem _root_.solution
    (hp : Nat.Prime p) (N : Nat) (q : TopCell hp (N + 1)) (i : Fin p) :
    (RelativeSubdivisionOneStepCells.cellSystem hp N).facetSignature (upperOccurrence hp N q) i =
      upperCylinderPoint (RefinedAffineMap.vertex hp (N + 1) q
        (Fin.cast (Nat.sub_add_cancel hp.pos).symm i)) := by
  let data := splitTopCellEquiv hp N q
  have hdata : (data.1.1, Fin.snoc data.1.2 data.2) = q := by
    exact (splitTopCellEquiv hp N).left_inv q
  change (RelativeSubdivisionOneStepCells.cellSystem hp N).facetSignature
      (upperOccurrenceBase hp N data.1 data.2) i = _
  rw [upperOccurrenceBase_facetSignature hp N data.1 data.2 i, hdata]
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepEndpoints
