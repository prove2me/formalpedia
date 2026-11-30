-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackAffinePullbackDescent.localVertexMap_assignment_value
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:47:45.841162+00:00
-- url     : https://prove2.me/submissions/eb59294c-ff05-4b16-a129-aa9c0ed8ebec

import Definitions.hex_23.hex_4d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointStackAffinePullbackCore
import Definitions.hex_17.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollar
import Definitions.hex_55.hex_aa.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierEquivariant
import Definitions.hex_bd.hex_0d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointStackAffinePullbackDescent
import Theorems.hex_1e.hex_c6.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_EndpointStackAffinePullbackDescent_vectorValue_assignment_sample

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackAffinePullbackDescent
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open EquivariantPrismVertexParameters
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackAffinePullbackDescent
theorem _root_.solution
    (hp : Nat.Prime p)
    {F : ContinuousCoordinateMap p}
    (A : RegularApproximation hp F)
    (hcompat : OneStepAffinePullbackCompatible hp A)
    (q : (Cells hp A.level).Cell)
    (i : Fin (p + 1)) :
    (localVertexMap hp (Cells hp A.level) (assignment hp A hcompat) q).value i =
      EndpointStackAffinePullbackCore.pullbackVertexValue (p - 1) q.2
        (fun j => A.map (RefinedAffineMap.vertex hp A.level q.1
          (parentIndex (p := p) hp j))) (cylinderIndex hp i) := by
  exact vectorValue_assignment_sample hp A hcompat (q, i)
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackAffinePullbackDescent
