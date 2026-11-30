-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KMajSum.place_div_natCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:56:19.150713+00:00
-- url     : https://prove2.me/submissions/3f5dca84-7820-4ca0-9d51-fbcc6e807e88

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
theorem _root_.solution (w : InfinitePlace K) {M : ℕ} (x : K) :
    w (x / (M : K)) = w x / M := by
  rw [← w.norm_embedding_eq, ← w.norm_embedding_eq, map_div₀, norm_div, map_natCast,
    Complex.norm_natCast]
end GlobalTheory.CompanionTheory.KMajSum
