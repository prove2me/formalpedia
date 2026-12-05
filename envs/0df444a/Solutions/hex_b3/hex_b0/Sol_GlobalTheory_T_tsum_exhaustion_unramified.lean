-- Prove2me | solution 1 for GlobalTheory.T.tsum_exhaustion_unramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:52:50.340526+00:00
-- url     : https://prove2.me/submissions/1682988f-c8f4-4962-9e30-61060a035e70

import Mathlib
import Definitions.hex_dd.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TsumExhaustionUnramified
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_7f.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TsumExhaustionUnramifiedStatement
import Theorems.hex_2b.hex_4a.Thm_GlobalTheory_CompanionTheory_Exhaustion_tsum_exhaust_prop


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
theorem _root_.solution : PositivityTheory.SiegelWeilFormula.Gunr.TsumExhaust := by
  first | exact @GlobalTheory.CompanionTheory.Exhaustion.tsum_exhaust_prop | exact GlobalTheory.CompanionTheory.Exhaustion.tsum_exhaust_prop | (intros; apply GlobalTheory.CompanionTheory.Exhaustion.tsum_exhaust_prop <;> assumption)
end _root_.GlobalTheory.T
