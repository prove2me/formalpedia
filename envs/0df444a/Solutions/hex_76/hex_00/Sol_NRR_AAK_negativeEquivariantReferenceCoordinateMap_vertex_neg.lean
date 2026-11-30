-- Prove2me | solution 1 for NRR.AAK.negativeEquivariantReferenceCoordinateMap_vertex_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:08:25.942244+00:00
-- url     : https://prove2.me/submissions/3480bbda-5f41-427c-b0a3-4d549afc03cf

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
    ∀ c i, (negativeEquivariantReferenceCoordinateMap hp).vertexValue c i < 0 := by
  intro c i
  have h := equivariantReference_vertex_lt_bound hp c i
  exact sub_neg.mpr (lt_of_le_of_lt (le_abs_self _) h)
end NRR.AAK
