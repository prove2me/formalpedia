-- Prove2me | solution 1 for GlobalTheory.T.unramified_rankin_selberg_local_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:45:45.814979+00:00
-- url     : https://prove2.me/submissions/8c193efb-5052-4582-a7b5-fd7f4e8ba44f

import Mathlib
import Definitions.hex_50.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedRankinSelbergLocalFactor
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_ba.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedRankinSelbergLocalFactorStatement
import Theorems.hex_24.hex_01.Thm_GlobalTheory_CompanionTheory_RSUnram_rankinSelberg_unramified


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
theorem _root_.solution : Ad3.Loc2 → Ad3.R.E4 := by
  first | exact @GlobalTheory.CompanionTheory.RSUnram.rankinSelberg_unramified | exact GlobalTheory.CompanionTheory.RSUnram.rankinSelberg_unramified | (intros; apply GlobalTheory.CompanionTheory.RSUnram.rankinSelberg_unramified <;> assumption)
end _root_.GlobalTheory.T
