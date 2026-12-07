-- Prove2me | solution 2 for NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary.facetTuple_zero_eq_base
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:03:07.638116+00:00
-- url     : https://prove2.me/submissions/37959986-f2c2-4a52-bd57-043740299cf0

import Definitions.hex_af.hex_24.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCylinderCombinatorics
import Definitions.hex_14.hex_9c.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteSimplexDoubleBoundary
import Definitions.hex_bc.hex_e4.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCylinderBoundary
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
open NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open EquivariantPrismNonhorizontalCancellation
open EquivariantPrismStableRelativeBoundary.FiniteSimplexDoubleBoundary
theorem solution
    (d : Nat) (q : RelativeSubdivisionCylinderCombinatorics.Cell d) :
    facetTuple d q 0 = RelativeSubdivisionCylinderCombinatorics.Oriented.baseFacetVertex d q := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
