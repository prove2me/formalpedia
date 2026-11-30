-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.Result.lowerHorizontalContribution_eq_neg_upperHorizontalContribution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:40:58.704703+00:00
-- url     : https://prove2.me/submissions/4faab689-0e00-4e30-bc56-e1e63ba50c7b

import Definitions.hex_4d.hex_1f.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGlobalCancellation
import Definitions.hex_55.hex_aa.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierEquivariant
import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Definitions.hex_11.hex_e1.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismNonhorizontalCancellation
import Theorems.hex_56.hex_10.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismNonhorizontalCancellation_nonhorizontalContribution_eq_zero_core
import Theorems.hex_8d.hex_bc.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGlobalCancellation_Result_lowerHorizontalContribution_eq_neg_upper_of_nonhorizontal_eq_zero
import Theorems.hex_60.hex_b6.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGlobalCancellation_lowerHorizontalContribution_eq_neg_upper_of_nonhorizontal_eq_zero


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
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open EquivariantPrismGenericPerturbation
open EquivariantPrismGlobalCancellation
open SubdivisionPrismCharts
open RefinedAffineMap
variable {p : Nat}
attribute [local instance] NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.topOrbitMemberFintype
attribute [local instance] NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.orbitFaceWitnessFintype
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation
namespace Result
theorem _root_.solution
    (hp : Nat.Prime p) (N L : Nat)
    {F0 F1 : EquivariantCoordinateHomotopy.ZeroFreeMap hp}
    (H : EquivariantCoordinateHomotopy.ZeroFreeHomotopy hp F0 F1)
    (m : Real) (R : Result hp N L H m) :
    lowerHorizontalContribution hp N L R.assignment =
      -upperHorizontalContribution hp N L R.assignment :=
  _root_.NRR.FoxNeuwirthOrderComplex.EquivariantPrismGlobalCancellation.lowerHorizontalContribution_eq_neg_upper_of_nonhorizontal_eq_zero
    hp N L R.assignment R.generalPosition
    (_root_.NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.nonhorizontalContribution_eq_zero_core
      hp N L R.assignment)
end Result
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation
