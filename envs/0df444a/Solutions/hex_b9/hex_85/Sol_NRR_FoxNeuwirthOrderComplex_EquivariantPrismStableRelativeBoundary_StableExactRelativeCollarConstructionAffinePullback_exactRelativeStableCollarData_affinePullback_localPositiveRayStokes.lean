-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableExactRelativeCollarConstructionAffinePullback.exactRelativeStableCollarData_affinePullback_localPositiveRayStokes
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:28:37.564439+00:00
-- url     : https://prove2.me/submissions/4e5045e1-7e9b-4ce9-949e-7faa47f9eaa3

import Definitions.hex_90.hex_65.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRouteBInstantiation
import Definitions.hex_22.hex_b2.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableCollarRelativeSubdivisionExact
import Definitions.hex_aa.hex_e0.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableExactRelativeCollarConstructionAffinePullback

set_option autoImplicit true
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableExactRelativeCollarConstructionAffinePullback
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open ExplicitAffineRelativeCollar.RouteB
open StableFullCollarRouteB
open StableFullCollarRouteBComplete
open StableFullCollarRouteBInstantiation
open StableCollarRelativeSubdivisionExact
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableExactRelativeCollarConstructionAffinePullback
theorem _root_.solution
    (hp : Nat.Prime p)
    (F₀ F₁ : ZeroFreeMap hp)
    (H : ZeroFreeHomotopy hp F₀ F₁)
    (A₀ : StableRegularApproximation hp F₀.map)
    (A₁ : StableRegularApproximation hp F₁.map) :
    (exactRelativeStableCollarData_affinePullback hp F₀ F₁ H A₀ A₁).collar.toFoxNeuwirthRelativeAffineCollar.LocalPositiveRayStokes hp
        (exactRelativeStableCollarData_affinePullback hp F₀ F₁ H A₀ A₁).assignment :=
  (exactRelativeStableCollarData_affinePullback hp F₀ F₁ H A₀ A₁).localPositiveRayStokes
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableExactRelativeCollarConstructionAffinePullback
