-- Prove2me | solution 1 for Formalism.L2.Th1.E.ShiftAnalyticW_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:27:42.222072+00:00
-- url     : https://prove2.me/submissions/d0d978c9-edcf-48dc-9421-ada4202686da

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_a5.hex_99.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_VIntegral
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Definitions.hex_a6.hex_dc.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_TransW
import Theorems.hex_d6.hex_c1.Thm_Formalism_L2_Th1_E_TransW_oddCase
import Theorems.hex_6b.hex_ec.Thm_Formalism_L2_Th1_E_TransW_shiftCase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.F (opU sgStar th0 taylor0)
open Formalism.L2.Th1.B (fExp)
open TransW
namespace Formalism.L2.Th1.E
theorem _root_.solution (hS : AnalyticSysW) (hA : PtWAdd) (hZ : PtWZero) : ShiftAnalyticW := by
  intro l _ L ι W hU hW ω₀ hω hω2 hx hOne s N hN hlN hNs
  by_cases hl2 : l = 2
  · exact shiftCase hS hA hZ hU hW ω₀ hω hω2 hx hOne s N hN hlN (hl2 ▸ hlN) hNs
  · exact oddCase hS hA hZ hU hW hl2 ω₀ hω hω2 hOne s N hN hlN hNs
end Formalism.L2.Th1.E
