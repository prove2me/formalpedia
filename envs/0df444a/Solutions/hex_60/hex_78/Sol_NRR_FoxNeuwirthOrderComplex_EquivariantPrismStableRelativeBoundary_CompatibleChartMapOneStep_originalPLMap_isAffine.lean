-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.CompatibleChartMapOneStep.originalPLMap_isAffine
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:11:09.500447+00:00
-- url     : https://prove2.me/submissions/cc873ec3-cbb4-4f83-83c2-87e10d49ffb6

import Definitions.hex_59.hex_42.Def_NRR_PrimePolyhedron_FoxNeuwirth_CompatibleRefinedChartHomotopy
import Definitions.hex_01.hex_b4.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarAssignmentCompose
import Definitions.hex_92.hex_b0.Def_NRR_PrimePolyhedron_FoxNeuwirth_CompatibleChartMapOneStep
import Theorems.hex_9d.hex_ac.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_CompatibleChartMapOneStep_baseOriginalPLMap_isAffine

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.CompatibleChartMapOneStep
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open AffinePositiveRayBoundary
open CompatibleRefinedChartHomotopy
open ExplicitAffineRelativeCollarAssignmentCompose
open ExplicitAffineRelativeCollar.Polynomials
open AffinePositiveRayBoundary.VertexMap
open EndpointFaceRefinement
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.CompatibleChartMapOneStep
theorem _root_.solution
    (hp : Nat.Prime p)
    {F : ContinuousCoordinateMap p}
    (A : RegularApproximation hp F) (k : Nat) :
    ChartMap.IsAffine (originalPLMap hp A k) :=
  (baseOriginalPLMap_isAffine hp A).refine k
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.CompatibleChartMapOneStep
