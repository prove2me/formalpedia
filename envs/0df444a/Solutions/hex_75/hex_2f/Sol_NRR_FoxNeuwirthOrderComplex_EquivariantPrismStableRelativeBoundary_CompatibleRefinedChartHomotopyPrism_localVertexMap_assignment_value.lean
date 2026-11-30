-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.CompatibleRefinedChartHomotopyPrism.localVertexMap_assignment_value
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:50:43.354151+00:00
-- url     : https://prove2.me/submissions/8b9ca433-2fb3-479a-9084-8f294d2b2cd7

import Definitions.hex_92.hex_b0.Def_NRR_PrimePolyhedron_FoxNeuwirth_CompatibleChartMapOneStep
import Definitions.hex_d9.hex_ce.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrismEndpoints
import Definitions.hex_52.hex_ea.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismSubdivisionMargin
import Definitions.hex_b1.hex_07.Def_NRR_PrimePolyhedron_FoxNeuwirth_CompatibleRefinedChartHomotopyPrism

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.CompatibleRefinedChartHomotopyPrism
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollarAssignmentCompose
open AffinePositiveRayBoundary
open CompatibleRefinedChartHomotopy
open SubdivisionPrismCharts
open EquivariantPrismSubdivisionMargin
open ExplicitAffineRelativeCollar.Polynomials
open AffinePositiveRayBoundary.VertexMap
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.CompatibleRefinedChartHomotopyPrism
theorem _root_.solution
    (hp : Nat.Prime p) {N : Nat} {K0 K1 : ChartMap hp N}
    (J : ChartHomotopy hp N K0 K1) (L : Nat)
    (q : PrismCell hp N L) (i : Fin (p + 1)) :
    (localVertexMap hp (RelativeCollarMiddlePrism.cellSystem hp N L) (assignment hp J L) q).value i =
      refinedPrismValue hp J L q
        (StandardSimplex.ofDelta (stdSimplex.vertex (S := Real) i)) := by
  rfl
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.CompatibleRefinedChartHomotopyPrism
