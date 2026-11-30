-- Prove2me | solution 1 for NRR.AAK.positiveReferenceIndex_eq_referenceIndex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:35:55.337054+00:00
-- url     : https://prove2.me/submissions/a7a868d3-73b7-4eec-a9a4-4ecbc09b4d88

import Definitions.hex_08.hex_19.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceCoordinateLift
import Definitions.hex_c2.hex_83.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedAffineMap
import Definitions.hex_6e.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_PositiveReferenceCoordinateMap
import Theorems.hex_25.hex_77.Thm_NRR_AAK_positiveReferenceCoordinateMap_vertex_pos
import Theorems.hex_88.hex_21.Thm_NRR_AAK_positiveReferenceCoordinateMap_deviation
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
    AffinePrismObstruction.positiveIndex hp (positiveReferenceCoordinateMap hp) =
      ReferenceAffineOrbitCount.referenceIndex hp := by
  funext q
  unfold AffinePrismObstruction.positiveIndex
  rw [CoordinateAffineVertexMap.positiveLocalZeroIndex_eq_localZeroIndex_of_vertex_pos
    hp _ (positiveReferenceCoordinateMap_vertex_pos hp)]
  rw [positiveReferenceCoordinateMap_deviation hp]
  rfl
end NRR.AAK
