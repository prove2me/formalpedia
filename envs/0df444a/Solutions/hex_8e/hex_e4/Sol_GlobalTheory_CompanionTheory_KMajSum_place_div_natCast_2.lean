-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.KMajSum.place_div_natCast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:43.956482+00:00
-- url     : https://prove2.me/submissions/338cb9a4-65c6-4a84-ac87-6b58c6d51a1c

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
theorem solution (w : InfinitePlace K) {M : ℕ} (x : K) :
    w (x / (M : K)) = w x / M := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
