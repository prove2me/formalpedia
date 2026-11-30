-- Prove2me | solution 1 for NRR.AAK.positiveEquivariantReferenceIndex_eq_referenceIndex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:32:22.245745+00:00
-- url     : https://prove2.me/submissions/433605ed-3e3d-40d2-85ab-f7f65edd32ff

import Definitions.hex_66.hex_51.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceAffineOrbitCount
import Definitions.hex_8d.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePrismObstruction
import Definitions.hex_47.hex_68.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantReferenceCoordinateMap
import Theorems.hex_59.hex_77.Thm_NRR_AAK_positiveEquivariantReferenceCoordinateMap_vertex_pos
import Theorems.hex_af.hex_57.Thm_NRR_AAK_positiveEquivariantReferenceCoordinateMap_deviation
import Theorems.hex_19.hex_14.Thm_NRR_FoxNeuwirthOrderComplex_CoordinateAffineVertexMap_positiveLocalZeroIndex_eq_localZeroIndex_of_vertex_pos
import Theorems.hex_ef.hex_c8.Thm_SphereOddDegree_RP_funext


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
    AffinePrismObstruction.positiveIndex hp
      (positiveEquivariantReferenceCoordinateMap hp) =
      ReferenceAffineOrbitCount.referenceIndex hp := by
  funext q
  unfold AffinePrismObstruction.positiveIndex
  rw [CoordinateAffineVertexMap.positiveLocalZeroIndex_eq_localZeroIndex_of_vertex_pos
    hp _ (positiveEquivariantReferenceCoordinateMap_vertex_pos hp)]
  rw [positiveEquivariantReferenceCoordinateMap_deviation hp]
  rfl
end NRR.AAK
