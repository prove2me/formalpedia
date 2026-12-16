-- Prove2me | solution 1 for GlobalTheory.T.maxSimplicialCellMultiplicity_lt_top_of_isPolyFan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:24:04.897484+00:00
-- url     : https://prove2.me/submissions/bec1fc40-9334-4730-8f21-021a45aa9b00

import Mathlib
import Definitions.hex_f1.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MaxSimplicialCellMultiplicityLtTopOfIsPolyFan
import Mathlib
import Definitions.hex_b5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotIsPrimZero
import Definitions.hex_88.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MaxSimplicialCellMultiplicityLtTopOfIsPolyFanStatement
import Theorems.hex_42.hex_6e.Thm_GlobalTheory_PolFan_maxMult_lt_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (q : ℕ) (φ : InvFun (𝓞 E)), IsPolyFan H.bar q φ → maxMult H.bar q φ < ⊤ := by
  first | exact @GlobalTheory.PolFan.maxMult_lt_top | exact GlobalTheory.PolFan.maxMult_lt_top | (intros; apply GlobalTheory.PolFan.maxMult_lt_top <;> assumption)
end _root_.GlobalTheory.T
