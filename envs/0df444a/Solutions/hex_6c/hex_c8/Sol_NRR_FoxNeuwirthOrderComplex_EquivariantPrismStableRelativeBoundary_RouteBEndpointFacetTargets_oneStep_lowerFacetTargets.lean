-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RouteBEndpointFacetTargets.oneStep_lowerFacetTargets
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:05:09.301627+00:00
-- url     : https://prove2.me/submissions/598a2c34-2dcf-4c24-9409-652a36ae445a

import Definitions.hex_81.hex_1e.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBFacetWitnessRealization
import Definitions.hex_e8.hex_04.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointStackIteratedAffinePullback
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Definitions.hex_f3.hex_3e.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBEndpointFacetTargets
import Theorems.hex_eb.hex_e1.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RouteBEndpointFacetTargets_oneStepLowerFacetTarget_determinant_ne_zero
import Theorems.hex_70.hex_24.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RouteBEndpointFacetTargets_oneStepLowerFacetTarget_respects_lower

set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RouteBEndpointFacetTargets
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ExplicitAffineRelativeCollar.RelativeGenericity
open ExplicitAffineRelativeCollar.RouteB
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open CompatibleRefinedChartHomotopy
open CompatibleChartMapOneStep
open EndpointStackIteratedAffinePullback
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RouteBEndpointFacetTargets
theorem _root_.solution
    (hp : Nat.Prime p)
    {F : ContinuousCoordinateMap p}
    (A : StableRegularApproximation hp F) :
    LowerFacetTargets hp (RelativeSubdivisionOneStepCells.cellSystem hp A.toRegularApproximation.level)
      (CompatibleChartMapOneStep.assignment hp
        (baseOriginalPLMap hp A.toRegularApproximation)) := by
  intro q k
  exact ⟨oneStepLowerFacetTarget hp A q k,
    oneStepLowerFacetTarget_respects_lower hp A q k,
    oneStepLowerFacetTarget_determinant_ne_zero hp A q k⟩
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RouteBEndpointFacetTargets
