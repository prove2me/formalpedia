-- Prove2me | solution 1 for PositivityTheory.ThKClose.matchEx_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:04:42.802882+00:00
-- url     : https://prove2.me/submissions/b8d5d2cf-e617-4e68-ac9d-a0188ac85b3d

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_eb.hex_0f.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_IsLocallyConstantFinprodEvalV
import Definitions.hex_3d.hex_b3.Def_Development_WeilBound_ThetaLifts_WeilDomination_MatchEx
import Theorems.hex_70.hex_f9.Thm_PositivityTheory_ThKClose_Partner_partner_of_big
import Theorems.hex_1a.hex_b8.Thm_PositivityTheory_ThKClose_Partner_partner_of_small
import Theorems.hex_04.hex_86.Thm_PositivityTheory_ThKClose_Partner_match_of_polMatch

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKClose
namespace PositivityTheory.ThKClose
theorem _root_.solution : GlobalTheory.ThK.KCoinv → GlobalTheory.ThK.MatchEx := by
  intro hK F E _ _ _ _ _ σ B a a' G X om om' R Rf hM
  exact ⟨fun Φ hΦ => Partner.partner_of_big hK hM hΦ, fun Φ' hΦ' => Partner.partner_of_small hM hΦ',
    fun Φ Φ' hS h => Partner.match_of_polMatch hM hS h⟩
end PositivityTheory.ThKClose
