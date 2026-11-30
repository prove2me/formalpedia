-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials.assignmentEvalHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:15:10.940152+00:00
-- url     : https://prove2.me/submissions/17ad98b1-f232-4d43-8303-25d041e22506

import Definitions.hex_77.hex_47.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismVertexParameters
import Definitions.hex_42.hex_0a.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePositiveRayBoundary
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Definitions.hex_76.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityPolynomials

set_option autoImplicit true
open NRR
open scoped BigOperators
open MvPolynomial
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials
open EquivariantPrismVertexParameters
open SubdivisionPrismCharts
open AffinePositiveRayBoundary
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials
theorem _root_.solution
    (hp : Nat.Prime p) (N L : Nat) (a : Assignment hp N L)
    (P : PolynomialRing hp N L) :
    assignmentEvalHom hp N L a P = MvPolynomial.eval a P := rfl
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials
