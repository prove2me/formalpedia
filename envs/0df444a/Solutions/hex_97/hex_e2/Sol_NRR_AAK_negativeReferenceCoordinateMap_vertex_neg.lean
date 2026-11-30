-- Prove2me | solution 1 for NRR.AAK.negativeReferenceCoordinateMap_vertex_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:21:12.881485+00:00
-- url     : https://prove2.me/submissions/b50a78bf-0aca-42aa-a584-71e7293b052d

import Definitions.hex_6e.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_PositiveReferenceCoordinateMap
import Definitions.hex_41.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_NegativeReferenceCoordinateMap
import Theorems.hex_a9.hex_85.Thm_NRR_AAK_referenceCoordinate_vertex_lt_bound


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
open FoxNeuwirthOrderComplex
variable {p : Nat}
namespace NRR.AAK
theorem _root_.solution
    (hp : Nat.Prime p) :
    ∀ c i, (negativeReferenceCoordinateMap hp).vertexValue c i < 0 := by
  intro c i
  have h := referenceCoordinate_vertex_lt_bound hp c i
  exact sub_neg.mpr (lt_of_le_of_lt (le_abs_self _) h)
end NRR.AAK
