-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KMajSum.norm_mixedEmbedding_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:56:08.003734+00:00
-- url     : https://prove2.me/submissions/de297aef-e088-450b-937d-cc289d47e22d

import Mathlib
import Definitions.hex_09.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableLatticeHeightSeries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Filter Topology
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KMajSum
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.KMajSum
theorem _root_.solution {w : InfinitePlace K} (hall : ∀ v : InfinitePlace K, v = w) (x : K) :
    ‖mixedEmbedding K x‖ ≤ w x := by
  rw [norm_eq_sup'_normAtPlace]
  refine Finset.sup'_le _ _ fun v _ => ?_
  rw [normAtPlace_apply, hall v]
end GlobalTheory.CompanionTheory.KMajSum
