-- Prove2me | solution 1 for GlobalTheory.Published.discreteSeriesSU_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:34:22.07197+00:00
-- url     : https://prove2.me/submissions/41c5defc-9b7b-4d71-b18a-03a82eddc1c6

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_e6.hex_1a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesSUIff_172eced74ecd2d8f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Published
open GlobalTheory.DSSU
namespace GlobalTheory.Published
theorem _root_.solution : DiscreteSeriesSU ↔ ∀ n : ℕ, 2 ≤ n → ∀ ε : Fin n → Bool, ClassS ε := Iff.rfl
end GlobalTheory.Published
