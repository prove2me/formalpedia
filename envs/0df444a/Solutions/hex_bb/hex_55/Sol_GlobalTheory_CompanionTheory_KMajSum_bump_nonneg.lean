-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KMajSum.bump_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:03:33.085265+00:00
-- url     : https://prove2.me/submissions/48fa075f-50b5-453f-b22c-5c919ab318ae

import Mathlib
import Definitions.hex_09.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableLatticeHeightSeries
import Theorems.hex_6b.hex_38.Thm_GlobalTheory_CompanionTheory_KMajSum_place_nonneg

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
theorem _root_.solution (w : InfinitePlace K) (M : ℕ) (x : K) : 0 ≤ bump w M x := by
  have := place_nonneg w x
  unfold bump
  split_ifs <;> positivity
end GlobalTheory.CompanionTheory.KMajSum
