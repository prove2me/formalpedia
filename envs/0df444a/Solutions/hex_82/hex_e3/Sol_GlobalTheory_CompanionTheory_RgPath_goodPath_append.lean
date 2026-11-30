-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgPath.goodPath_append
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:41:38.231887+00:00
-- url     : https://prove2.me/submissions/7f58c36c-df23-4079-9918-e1e263ca553b

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_00.hex_fd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_GoodPathReplicate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset CompanionTheory.RgExh
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgPath
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RgPath
theorem _root_.solution (χ : Fin n → ℂ) (l l' : List (Fin n)) (h : GoodPath χ l)
    (h' : GoodPath (pathEnd χ l) l') : GoodPath χ (l ++ l') := by
  induction l generalizing χ with
  | nil => exact h'
  | cons s l ih => exact ⟨h.1, ih _ h.2 h'⟩
end GlobalTheory.CompanionTheory.RgPath
