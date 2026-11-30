-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials.eval_genericityPolynomial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:24:21.3531+00:00
-- url     : https://prove2.me/submissions/9246a479-0ea7-4f2b-b59e-dd58a2cc974b

import Definitions.hex_77.hex_47.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismVertexParameters
import Definitions.hex_42.hex_0a.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePositiveRayBoundary
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Definitions.hex_76.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityPolynomials
import Theorems.hex_ca.hex_e3.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityPolynomials_eval_facetDeterminantPolynomial
import Theorems.hex_4a.hex_3a.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityPolynomials_eval_codimTwoMinorPolynomial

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
    (a : Assignment hp N L) (i : GenericityIndex hp N L) :
    MvPolynomial.eval a (genericityPolynomial hp N L i) =
      match i with
      | Sum.inl qk =>
          AffinePositiveRayBoundary.VertexMap.facetDeterminant hp
            (localVertexMap hp N L a qk.1) qk.2
      | Sum.inr qf => Matrix.det (codimTwoDeviationMatrix hp N L a qf.1 qf.2) := by
  cases i with
  | inl qk => exact eval_facetDeterminantPolynomial hp N L a qk.1 qk.2
  | inr qf => exact eval_codimTwoMinorPolynomial hp N L a qf.1 qf.2
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials
