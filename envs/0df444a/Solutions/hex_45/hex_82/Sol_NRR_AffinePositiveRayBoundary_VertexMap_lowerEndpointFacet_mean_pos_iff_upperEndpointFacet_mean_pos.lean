-- Prove2me | solution 1 for NRR.AffinePositiveRayBoundary.VertexMap.lowerEndpointFacet_mean_pos_iff_upperEndpointFacet_mean_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:34:40.995623+00:00
-- url     : https://prove2.me/submissions/e0ab9bea-651b-4a40-a40a-6d2e893ab41d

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
    (hregular : FacetRegular hp V) (havoid : AvoidsOrigin V)
    (w : StandardSimplex p)
    (hw : ∀ q : Fin (p - 1), deviation hp (affineValue V w) q = 0) :
    0 < mean hp
        (facetAffineValue V (lowerEndpointIndex hp V hregular w)
          (lowerEndpointFacetPoint hp V hregular w)) ↔
      0 < mean hp
        (facetAffineValue V (upperEndpointIndex hp V hregular w)
          (upperEndpointFacetPoint hp V hregular w)) := by
  rw [lowerEndpoint_facetAffineValue_eq, upperEndpoint_facetAffineValue_eq]
  exact lowerEndpoint_mean_pos_iff_upperEndpoint_mean_pos hp V hregular havoid w hw
end NRR.AffinePositiveRayBoundary.VertexMap
