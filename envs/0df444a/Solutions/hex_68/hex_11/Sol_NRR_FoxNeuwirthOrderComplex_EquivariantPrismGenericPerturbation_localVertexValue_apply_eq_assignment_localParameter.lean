-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation.localVertexValue_apply_eq_assignment_localParameter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:16:32.051698+00:00
-- url     : https://prove2.me/submissions/a83c2351-4cb7-4cb4-852b-00183eea4eb3

import Definitions.hex_c1.hex_74.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityNonzero
import Definitions.hex_08.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteMultivariateGenericPerturbation
import Definitions.hex_15.hex_1d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericPerturbation

set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open NRR
open scoped BigOperators
open MvPolynomial Polynomial
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation
open AffinePositiveRayBoundary
open EquivariantCoordinateHomotopy
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open EquivariantPrismGenericityNonzero
open SubdivisionPrismCharts
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation
theorem _root_.solution
    (hp : Nat.Prime p) (N L : Nat)
    (a : Assignment hp N L) (q : PrismCell hp N L)
    (i : Fin (p + 1)) (j : Fin p) :
    localVertexValue hp N L a q i j =
      a (localParameter hp N L q i j) := rfl
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation
