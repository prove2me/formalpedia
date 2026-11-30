-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials.genericityPolynomial_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:01:08.516368+00:00
-- url     : https://prove2.me/submissions/e77b262c-c95e-462e-98c8-7c0b34c024ad

import Definitions.hex_76.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityPolynomials
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
import Definitions.hex_c1.hex_74.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityNonzero
import Theorems.hex_71.hex_7d.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityNonzero_genericityPolynomial_ne_zero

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
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials
theorem _root_.solution
    (hp : Nat.Prime p) (N L : Nat) :
    ∀ i : GenericityIndex hp N L,
      genericityPolynomial hp N L i ≠ 0 :=
  EquivariantPrismGenericityNonzero.genericityPolynomial_ne_zero hp N L
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials
