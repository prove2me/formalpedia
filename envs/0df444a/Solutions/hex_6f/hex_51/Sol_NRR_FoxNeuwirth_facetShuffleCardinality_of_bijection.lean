-- Prove2me | solution 1 for NRR.FoxNeuwirth.facetShuffleCardinality_of_bijection
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:36:08.782139+00:00
-- url     : https://prove2.me/submissions/db3fceff-e891-4c5f-b52e-487e8c3760e9

import Definitions.hex_39.hex_39.Def_NRR_PrimePolyhedron_FoxNeuwirth_ModPOrbitCycle
import Definitions.hex_79.hex_68.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteAffineZeroCount
import Definitions.hex_7a.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_ActualCellularBoundary

set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
open scoped BigOperators
variable {p : Nat}
open NRR.FoxNeuwirth
namespace NRR.FoxNeuwirth
theorem _root_.solution
    (hp : Nat.Prime p) (H : FacetShuffleBijection hp) :
    FacetShuffleCardinality hp := by
  intro a ha
  let k := facetLeftSize hp a ha
  let e : TopExtension a ≃ ShuffleIndex p k :=
    Equiv.ofBijective (topExtensionToShuffle hp a ha) (H a ha)
  refine ⟨k, facetLeftSize_pos hp a ha, facetLeftSize_lt hp a ha, ?_⟩
  calc
    topExtensionMultiplicity a = Fintype.card (TopExtension a) :=
      (card_topExtension a).symm
    _ = Fintype.card (ShuffleIndex p k) := Fintype.card_congr e
    _ = p.choose k := ShuffleIndex.card p k
end NRR.FoxNeuwirth
