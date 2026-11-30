-- Prove2me | solution 1 for GlobalTheory.T.cmValues_exponent_log_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T22:45:52.937316+00:00
-- url     : https://prove2.me/submissions/78b0ec80-5566-41a7-8730-e39f1f5d38b0

import Mathlib
import Definitions.hex_b6.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmValuesExponentLogSumLe
import Definitions.hex_02.hex_8b.Def_Formalism_PairingDivisors_StatementN
import Definitions.hex_40.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmValuesExponentLogSumLeStatement
import Theorems.hex_0b.hex_43.Thm_GlobalTheory_dividedPowerValuations_cESum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Formalism.PairingDivisionLocalBalance.CESum := by
  first | exact @GlobalTheory.dividedPowerValuations_cESum | exact GlobalTheory.dividedPowerValuations_cESum | (intros; apply GlobalTheory.dividedPowerValuations_cESum <;> assumption)
end _root_.GlobalTheory.T
