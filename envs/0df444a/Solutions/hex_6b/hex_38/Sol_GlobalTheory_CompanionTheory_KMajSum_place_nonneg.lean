-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KMajSum.place_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:56:00.034011+00:00
-- url     : https://prove2.me/submissions/65b07861-f11f-41d9-b61b-a2e7c932d15d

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
theorem _root_.solution (w : InfinitePlace K) (x : K) : 0 ≤ w x := by
  rw [← w.norm_embedding_eq]
  exact norm_nonneg _
end GlobalTheory.CompanionTheory.KMajSum
