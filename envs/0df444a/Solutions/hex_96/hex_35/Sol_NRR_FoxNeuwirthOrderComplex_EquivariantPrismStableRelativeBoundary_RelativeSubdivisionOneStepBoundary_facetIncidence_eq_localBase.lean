-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepBoundary.facetIncidence_eq_localBase
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:36:05.114155+00:00
-- url     : https://prove2.me/submissions/8b2cb87b-6a72-4bf5-8353-607c3487bcf9

import Definitions.hex_f2.hex_32.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionOneStepBoundaryBase
import Definitions.hex_bc.hex_e4.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCylinderBoundary
import Definitions.hex_11.hex_e1.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismNonhorizontalCancellation
import Definitions.hex_c7.hex_ae.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionOneStepBoundary
import Theorems.hex_b0.hex_45.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RelativeSubdivisionOneStepBoundary_facetIncidence_eq_localFullBoundary
import Theorems.hex_33.hex_b1.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderBoundary_fullBoundaryPairing_eq_base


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
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepBoundary
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open ExplicitAffineRelativeCollar
open EquivariantPrismVertexParameters
open RefinedAffineMap
open EquivariantPrismNonhorizontalCancellation
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepBoundary
theorem _root_.solution
    (hp : Nat.Prime p) (N : Nat)
    (s : (RelativeSubdivisionOneStepCells.cellSystem hp N).Facet) :
    (RelativeSubdivisionOneStepCells.cellSystem hp N).facetIncidence s =
      ∑ q : TopCell hp N,
        RefinedAffineMap.coefficient hp N q *
          NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary.basePairing (ZMod p) (p - 1)
            (localTupleWeight hp N s q) := by
  rw [facetIncidence_eq_localFullBoundary]
  apply Finset.sum_congr rfl
  intro q hq
  rw [NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary.fullBoundaryPairing_eq_base]
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepBoundary
