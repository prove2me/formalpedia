-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.genericityPolynomial_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:59:56.965235+00:00
-- url     : https://prove2.me/submissions/ab45aa12-793f-40f3-bfd1-9b01ec5ae063

import Definitions.hex_76.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityPolynomials
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
import Definitions.hex_c1.hex_74.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityNonzero
import Theorems.hex_9c.hex_96.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityNonzero_facetDeterminantPolynomial_ne_zero
import Theorems.hex_77.hex_ef.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityNonzero_codimTwoMinorPolynomial_ne_zero

set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
open MvPolynomial
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open SubdivisionPrismCharts
open AffinePositiveRayBoundary
open ReferenceAffineOrbitCount
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero
theorem _root_.solution
    (hp : Nat.Prime p) (N L : Nat) :
    ∀ i : GenericityIndex hp N L,
      genericityPolynomial hp N L i ≠ 0 := by
  intro i
  cases i with
  | inl qk =>
      exact facetDeterminantPolynomial_ne_zero hp N L qk.1 qk.2
  | inr qf =>
      exact codimTwoMinorPolynomial_ne_zero hp N L qf.1 qf.2
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero
