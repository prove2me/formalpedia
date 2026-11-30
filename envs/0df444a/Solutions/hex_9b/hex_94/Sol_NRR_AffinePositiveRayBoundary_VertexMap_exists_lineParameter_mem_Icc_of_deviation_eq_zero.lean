-- Prove2me | solution 1 for NRR.AffinePositiveRayBoundary.VertexMap.exists_lineParameter_mem_Icc_of_deviation_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:33:18.219127+00:00
-- url     : https://prove2.me/submissions/9228b063-a609-4c28-ab2c-208e2ce65e3b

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
    (hregular : FacetRegular hp V)
    (w₀ w₁ : StandardSimplex p)
    (hw₀ : ∀ q : Fin (p - 1), deviation hp (affineValue V w₀) q = 0)
    (hw₁ : ∀ q : Fin (p - 1), deviation hp (affineValue V w₁) q = 0) :
    ∃ t : Real,
      t ∈ Set.Icc (lowerParameter hp V hregular w₀)
        (upperParameter hp V hregular w₀) ∧
      ∃ ht : LineFeasible hp V w₀ t,
        w₁ = lineSimplexPoint hp V w₀ t ht := by
  obtain ⟨t, ht, hpoint⟩ :=
    exists_lineSimplexPoint_eq_of_deviation_eq_zero hp V hregular w₀ w₁ hw₀ hw₁
  exact ⟨t, (lineFeasible_iff_mem_Icc hp V hregular w₀ t).1 ht, ht, hpoint⟩
end NRR.AffinePositiveRayBoundary.VertexMap
