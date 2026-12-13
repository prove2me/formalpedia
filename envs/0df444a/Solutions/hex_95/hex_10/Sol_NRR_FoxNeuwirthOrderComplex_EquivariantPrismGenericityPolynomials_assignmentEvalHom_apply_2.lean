-- Prove2me | solution 2 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials.assignmentEvalHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:03:04.498163+00:00
-- url     : https://prove2.me/submissions/d7ccd236-0328-445b-ac09-384c2f916d43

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
theorem solution
    (hp : Nat.Prime p) (N L : Nat) (a : Assignment hp N L)
    (P : PolynomialRing hp N L) :
    assignmentEvalHom hp N L a P = MvPolynomial.eval a P := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold assignmentEvalHom; try unfold MvPolynomial.eval; first | rfl | simp_all | ring | omega | grind | aesop)
