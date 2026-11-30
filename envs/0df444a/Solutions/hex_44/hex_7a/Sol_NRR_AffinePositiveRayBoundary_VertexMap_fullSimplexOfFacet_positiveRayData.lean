-- Prove2me | solution 1 for NRR.AffinePositiveRayBoundary.VertexMap.fullSimplexOfFacet_positiveRayData
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:34:31.066525+00:00
-- url     : https://prove2.me/submissions/d0aaf7b0-5622-4995-9352-f914651d4e3d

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
    (hp : Nat.Prime p) (V : VertexMap p) (k : Fin (p + 1))
    (u : StandardSimplex (p - 1))
    (hdev : ∀ q : Fin (p - 1), deviation hp (facetAffineValue V k u) q = 0)
    (hmean : 0 < mean hp (facetAffineValue V k u)) :
    (∀ q : Fin (p - 1),
      deviation hp (affineValue V (fullSimplexOfFacet hp k u)) q = 0) ∧
      0 < mean hp (affineValue V (fullSimplexOfFacet hp k u)) :=
  ⟨fullSimplexOfFacet_deviation_eq_zero hp V k u hdev,
    fullSimplexOfFacet_mean_pos hp V k u hmean⟩
end NRR.AffinePositiveRayBoundary.VertexMap
