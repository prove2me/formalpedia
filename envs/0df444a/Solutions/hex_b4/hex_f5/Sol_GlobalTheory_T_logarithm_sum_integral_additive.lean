-- Prove2me | solution 1 for GlobalTheory.T.logarithm_sum_integral_additive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:44:27.915033+00:00
-- url     : https://prove2.me/submissions/17b678c8-64d9-4f7a-992b-68a40de4530e

import Mathlib
import Definitions.hex_e2.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogarithmSumIntegralAdditive
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_e2.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogarithmSumIntegralAdditiveStatement
import Theorems.hex_34.hex_d3.Thm_GlobalTheory_IsoTriv_log_sum_additive_preserves_integrality


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IsoTriv
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : AddSt := by
  first | exact @GlobalTheory.IsoTriv.log_sum_additive_preserves_integrality | exact GlobalTheory.IsoTriv.log_sum_additive_preserves_integrality | (intros; apply GlobalTheory.IsoTriv.log_sum_additive_preserves_integrality <;> assumption)
end _root_.GlobalTheory.T
