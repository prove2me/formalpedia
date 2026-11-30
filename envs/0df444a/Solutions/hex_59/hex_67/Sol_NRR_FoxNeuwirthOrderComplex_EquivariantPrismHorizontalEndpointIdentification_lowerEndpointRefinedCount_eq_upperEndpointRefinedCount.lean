-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismHorizontalEndpointIdentification.lowerEndpointRefinedCount_eq_upperEndpointRefinedCount
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:11:34.765497+00:00
-- url     : https://prove2.me/submissions/8905b846-3fff-429e-b543-c6ce163f0d33

import Definitions.hex_11.hex_e1.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismNonhorizontalCancellation
import Definitions.hex_b1.hex_78.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismHorizontalEndpointIdentification
import Theorems.hex_2d.hex_56.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismHorizontalEndpointIdentification_lowerHorizontalContribution_eq_neg_lowerEndpointRefinedCount
import Theorems.hex_55.hex_ed.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismHorizontalEndpointIdentification_upperHorizontalContribution_eq_upperEndpointRefinedCount
import Theorems.hex_8d.hex_bc.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGlobalCancellation_Result_lowerHorizontalContribution_eq_neg_upper_of_nonhorizontal_eq_zero
import Theorems.hex_60.hex_b6.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGlobalCancellation_lowerHorizontalContribution_eq_neg_upper_of_nonhorizontal_eq_zero
import Theorems.hex_56.hex_10.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismNonhorizontalCancellation_nonhorizontalContribution_eq_zero_core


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
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismHorizontalEndpointIdentification
open AffinePositiveRayBoundary
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open EquivariantPrismGenericPerturbation
open EquivariantPrismGlobalCancellation
open EquivariantPrismNonhorizontalCancellation
open SubdivisionPrismCharts
open RefinedAffineMap
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismHorizontalEndpointIdentification
theorem _root_.solution
    (hp : Nat.Prime p) (N L : Nat) (a : Assignment hp N L)
    (hgp : ∀ q : PrismCell hp N L,
      AffinePositiveRayBoundary.VertexMap.GeneralPosition hp
        (localVertexMap hp N L a q)) :
    lowerEndpointRefinedCount hp N L a =
      upperEndpointRefinedCount hp N L a := by
  have hside :=
    EquivariantPrismNonhorizontalCancellation.nonhorizontalContribution_eq_zero_core
      hp N L a
  have hbalance :=
    EquivariantPrismGlobalCancellation.lowerHorizontalContribution_eq_neg_upper_of_nonhorizontal_eq_zero
      hp N L a hgp hside
  rw [lowerHorizontalContribution_eq_neg_lowerEndpointRefinedCount,
    upperHorizontalContribution_eq_upperEndpointRefinedCount] at hbalance
  exact neg_injective hbalance
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismHorizontalEndpointIdentification
