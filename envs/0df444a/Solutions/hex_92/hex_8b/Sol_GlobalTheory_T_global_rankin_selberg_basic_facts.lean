-- Prove2me | solution 1 for GlobalTheory.T.global_rankin_selberg_basic_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:09:31.060423+00:00
-- url     : https://prove2.me/submissions/f6ee2b1d-a03a-4614-bd26-dfdbcf90f6ad

import Mathlib
import Definitions.hex_89.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalRankinSelbergBasicFacts
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1a.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalRankinSelbergBasicFactsStatement
import Theorems.hex_f0.hex_4e.Thm_GlobalTheory_CompanionTheory_RankinQ_b0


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
theorem _root_.solution : Ad3.R.B0 := by
  first | exact @GlobalTheory.CompanionTheory.RankinQ.b0 | exact GlobalTheory.CompanionTheory.RankinQ.b0 | (intros; apply GlobalTheory.CompanionTheory.RankinQ.b0 <;> assumption)
end _root_.GlobalTheory.T
