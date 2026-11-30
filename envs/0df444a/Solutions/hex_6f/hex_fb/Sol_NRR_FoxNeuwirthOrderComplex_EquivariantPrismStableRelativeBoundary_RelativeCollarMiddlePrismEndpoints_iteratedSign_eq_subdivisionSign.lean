-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeCollarMiddlePrismEndpoints.iteratedSign_eq_subdivisionSign
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:51:12.534099+00:00
-- url     : https://prove2.me/submissions/3290688f-bc5e-49d2-a9dc-d9cb98d27493

import Definitions.hex_32.hex_d5.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrismBoundary
import Definitions.hex_07.hex_3b.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrismEndpointsCore
import Definitions.hex_d9.hex_ce.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrismEndpoints
import Theorems.hex_b5.hex_e1.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismHorizontalEndpointIdentification_endpointRefinementWord_sign


set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeCollarMiddlePrismEndpoints
open ExplicitAffineRelativeCollar
open EquivariantPrismGlobalCancellation
open EquivariantPrismNonhorizontalCancellation
open EquivariantPrismHorizontalEndpointIdentification
open EquivariantPrismVertexParameters
open RelativeCollarMiddlePrism
open RelativeCollarMiddlePrismBoundary
open EndpointFaceRefinement
open RelativeCollarMiddlePrismEndpointsCore
open SubdivisionPrismCharts
open RefinedAffineMap
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeCollarMiddlePrismEndpoints
theorem _root_.solution
    (hp : Nat.Prime p) (L : Nat) (eta : RefinementWord p L) :
    EquivariantPrismNonhorizontalCancellation.iteratedSign (n := p - 1) (ZMod p) L
        (endpointRefinementWord hp L eta) =
      subdivisionSign L eta :=
  endpointRefinementWord_sign hp L eta
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeCollarMiddlePrismEndpoints
