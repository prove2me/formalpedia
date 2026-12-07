-- Prove2me | solution 1 for GlobalTheory.T.rankin_selberg_seventh_of_second
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:13:08.216316+00:00
-- url     : https://prove2.me/submissions/8d91b489-70f6-407e-a895-8ba7808f56bb

import Mathlib
import Definitions.hex_71.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergSeventhOfSecond
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_00.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergSeventhOfSecondStatement
import Theorems.hex_94.hex_e7.Thm_GlobalTheory_CompanionTheory_RSPlane_a7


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
theorem _root_.solution : Ad3.R.A2 → Ad3.R.A7 := by
  first | exact @GlobalTheory.CompanionTheory.RSPlane.a7 | exact GlobalTheory.CompanionTheory.RSPlane.a7 | (intros; apply GlobalTheory.CompanionTheory.RSPlane.a7 <;> assumption)
end _root_.GlobalTheory.T
