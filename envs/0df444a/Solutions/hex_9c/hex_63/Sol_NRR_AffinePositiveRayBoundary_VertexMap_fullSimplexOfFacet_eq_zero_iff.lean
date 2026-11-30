-- Prove2me | solution 1 for NRR.AffinePositiveRayBoundary.VertexMap.fullSimplexOfFacet_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:34:10.496458+00:00
-- url     : https://prove2.me/submissions/5de13c2b-3da5-42be-8816-af0f5b5673c0

import Definitions.hex_c2.hex_83.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedAffineMap
import Definitions.hex_77.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexChain
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.Tuple.Basic
import Definitions.hex_42.hex_0a.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePositiveRayBoundary
import Theorems.hex_45.hex_ac.Thm_NRR_AffinePositiveRayBoundary_VertexMap_fullSimplexOfFacet_pos_of_ne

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
    (hp : Nat.Prime p) (k : Fin (p + 1))
    (u : StandardSimplex (p - 1))
    (hu : StandardSimplex.IsInterior u)
    (j : Fin (p + 1)) :
    fullSimplexOfFacet hp k u j = 0 ↔ j = k := by
  constructor
  · intro hjzero
    by_contra hj
    have hjpos := fullSimplexOfFacet_pos_of_ne hp k u hu j hj
    linarith
  · intro hj
    subst j
    exact fullSimplexOfFacet_omitted_eq_zero hp k u
end NRR.AffinePositiveRayBoundary.VertexMap
