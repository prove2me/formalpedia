-- Prove2me | solution 1 for GlobalTheory.T.rankin_selberg_third_of_second_fourth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:46:28.872032+00:00
-- url     : https://prove2.me/submissions/6aeb2e77-51a6-4487-a5ec-30db5f05d1ef

import Mathlib
import Definitions.hex_af.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergThirdOfSecondFourth
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_08.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergThirdOfSecondFourthStatement
import Theorems.hex_21.hex_55.Thm_GlobalTheory_CompanionTheory_RankinSelbergTorusIntegrals_main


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
theorem _root_.solution : Ad3.R.A2 → Ad3.R.A4 → Ad3.R.A3 := by
  first | exact @GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.main | exact GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.main | (intros; apply GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.main <;> assumption)
end _root_.GlobalTheory.T
