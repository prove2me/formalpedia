-- Prove2me | solution 1 for NRR.AffinePositiveRayBoundary.VertexMap.lineCoordinate_parameter_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:22:28.894912+00:00
-- url     : https://prove2.me/submissions/4289b980-ad27-4596-98be-1231344e45bb

import Definitions.hex_c2.hex_83.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedAffineMap
import Definitions.hex_77.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexChain
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.Tuple.Basic
import Definitions.hex_42.hex_0a.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePositiveRayBoundary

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
open NRR.AffinePositiveRayBoundary
variable {p : Nat}
open NRR.AffinePositiveRayBoundary.VertexMap
namespace NRR.AffinePositiveRayBoundary.VertexMap
theorem _root_.solution
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p)
    {t₀ t₁ : Real}
    (hline : (fun k : Fin (p + 1) => lineCoordinate hp V w t₀ k) =
      fun k : Fin (p + 1) => lineCoordinate hp V w t₁ k) :
    t₀ = t₁ := by
  have hk := congrFun hline (0 : Fin (p + 1))
  have hc : cofactorDirection hp V (0 : Fin (p + 1)) ≠ 0 :=
    cofactorDirection_ne_zero hp V hregular 0
  have hmul : (t₀ - t₁) * cofactorDirection hp V (0 : Fin (p + 1)) = 0 := by
    unfold lineCoordinate at hk
    linarith
  have hdiff : t₀ - t₁ = 0 := (mul_eq_zero.mp hmul).resolve_right hc
  linarith
end NRR.AffinePositiveRayBoundary.VertexMap
