-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBFacetGeometry.fullCollar_frozenFacetTargets
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:13:47.644351+00:00
-- url     : https://prove2.me/submissions/0db9af8a-3e34-4868-b85a-81ab12ce6281

import Definitions.hex_4e.hex_3e.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRouteBGeometry
import Definitions.hex_a7.hex_d7.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBFacetTargetComposition
import Definitions.hex_61.hex_ac.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRouteBFacetGeometry
import Theorems.hex_0a.hex_39.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableFullCollarRouteBFacetGeometry_upperCollar_upperFacetTargets
import Theorems.hex_fe.hex_c8.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableFullCollarRouteBFacetGeometry_lowerMiddleCollar_lowerFacetTargets
import Theorems.hex_6a.hex_93.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RouteBFacetTargetComposition_frozenFacetTargets_combined


set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBFacetGeometry
open RefinedAffineMap
open EquivariantCoordinateHomotopy
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ExplicitAffineRelativeCollarCompose
open ExplicitAffineRelativeCollarReverse
open ExplicitAffineRelativeCollarAssignmentCompose
open ExplicitAffineRelativeCollarAssignmentReverse
open ExplicitAffineRelativeCollarComposeDescribed
open CompatibleRefinedChartHomotopy
open CompatibleRefinedChartHomotopyPrism
open ChartMapCollarRepresentation
open EndpointStackIteratedAffinePullback
open RelativeSubdivisionEndpointCollar
open RelativeCollarMiddlePrismEndpoints
open StableFullCollarOriginMargin
open StableFullCollarConstructionAffinePullback
open StableFullCollarOriginMarginAffinePullback
open StableFullCollarRouteB
open RouteBEndpointFacetTargets
open RouteBFacetTargetComposition
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open ExplicitAffineRelativeCollar.RouteB
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBFacetGeometry
theorem _root_.solution
    (hp : Nat.Prime p)
    (F0 F1 : ZeroFreeMap hp)
    (H : ZeroFreeHomotopy hp F0 F1)
    (A0 : StableRegularApproximation hp F0.map)
    (A1 : StableRegularApproximation hp F1.map)
    (L : Nat) :
    FrozenFacetTargets hp (fullCollar hp A0 A1 L).cells
      (fullAssignment hp F0 F1 H A0 A1 L) :=
  frozenFacetTargets_combined hp (lowerMiddleCollar hp A0 A1 L).cells
    (upperCollar hp A0 A1 L).cells (lowerMiddleAssignment hp F0 F1 H A0 A1 L)
    (upperAssignment hp A0 A1 L) (upperSeam hp F0 F1 H A0 A1 L)
    (lowerMiddleCollar_lowerFacetTargets hp F0 F1 H A0 A1 L)
    (upperCollar_upperFacetTargets hp A0 A1 L)
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBFacetGeometry
