-- Prove2me | solution 3 for NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary.facetTuple_zero_eq_base
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:44:40.577336+00:00
-- url     : https://prove2.me/submissions/518a4c6f-c613-4ae7-9b9a-8cbd5922e1e9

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold facetTuple; try unfold RelativeSubdivisionCylinderCombinatorics.Oriented.baseFacetVertex; first | rfl | ring | abel | norm_num | simp_all | grind)
