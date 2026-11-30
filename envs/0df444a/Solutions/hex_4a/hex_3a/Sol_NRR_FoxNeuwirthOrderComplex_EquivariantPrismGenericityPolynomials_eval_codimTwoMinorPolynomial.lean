-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials.eval_codimTwoMinorPolynomial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:23:13.479578+00:00
-- url     : https://prove2.me/submissions/7d022a42-e567-4336-85fd-ceb0e581337c

import Definitions.hex_77.hex_47.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismVertexParameters
import Definitions.hex_42.hex_0a.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePositiveRayBoundary
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Definitions.hex_76.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityPolynomials
import Theorems.hex_c9.hex_a2.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityPolynomials_map_codimTwoDeviationMatrixPolynomial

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
    (hp : Nat.Prime p) (N L : Nat)
    (a : Assignment hp N L) (q : PrismCell hp N L) (f : CodimTwoFace p) :
    MvPolynomial.eval a (codimTwoMinorPolynomial hp N L q f) =
      Matrix.det (codimTwoDeviationMatrix hp N L a q f) := by
  change assignmentEvalHom hp N L a
      (Matrix.det (codimTwoDeviationMatrixPolynomial hp N L q f)) = _
  rw [RingHom.map_det]
  rw [map_codimTwoDeviationMatrixPolynomial]
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials
