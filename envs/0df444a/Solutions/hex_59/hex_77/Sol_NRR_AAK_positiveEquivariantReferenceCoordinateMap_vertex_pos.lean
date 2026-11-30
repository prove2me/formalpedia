-- Prove2me | solution 1 for NRR.AAK.positiveEquivariantReferenceCoordinateMap_vertex_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:06:49.477075+00:00
-- url     : https://prove2.me/submissions/82f6e529-8eb4-49f1-b084-97eee42ca8c8

import Definitions.hex_66.hex_51.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceAffineOrbitCount
import Definitions.hex_8d.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePrismObstruction
import Definitions.hex_47.hex_68.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantReferenceCoordinateMap
import Theorems.hex_d0.hex_e7.Thm_NRR_AAK_equivariantReference_vertex_lt_bound

set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open NRR.AAK
open scoped BigOperators
open FoxNeuwirthOrderComplex
variable {p : Nat}
namespace NRR.AAK
theorem _root_.solution
    (hp : Nat.Prime p) :
    ∀ c i, 0 < (positiveEquivariantReferenceCoordinateMap hp).vertexValue c i := by
  intro c i
  have h := equivariantReference_vertex_lt_bound hp c i
  unfold positiveEquivariantReferenceCoordinateMap
  linarith [(abs_lt.mp h).1]
end NRR.AAK
