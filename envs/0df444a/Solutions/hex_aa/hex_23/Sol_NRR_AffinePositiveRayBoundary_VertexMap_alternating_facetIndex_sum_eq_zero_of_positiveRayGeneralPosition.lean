-- Prove2me | solution 1 for NRR.AffinePositiveRayBoundary.VertexMap.alternating_facetIndex_sum_eq_zero_of_positiveRayGeneralPosition
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:26:10.60145+00:00
-- url     : https://prove2.me/submissions/3eb00d39-fd26-4f2f-8367-6d43617af185

import Definitions.hex_c2.hex_83.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedAffineMap
import Definitions.hex_77.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexChain
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.Tuple.Basic
import Definitions.hex_42.hex_0a.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePositiveRayBoundary
import Theorems.hex_f6.hex_1f.Thm_NRR_AffinePositiveRayBoundary_VertexMap_alternating_facetIndex_sum_eq_zero_of_certificate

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
    (hgp : PositiveRayGeneralPosition hp V) :
    ∑ k : Fin (p + 1), facetIndex hp V k = 0 :=
  alternating_facetIndex_sum_eq_zero_of_certificate hp V
    (rayBoundaryCertificate_of_positiveRayGeneralPosition hp V hgp)
end NRR.AffinePositiveRayBoundary.VertexMap
