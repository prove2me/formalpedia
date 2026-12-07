-- Prove2me | solution 1 for GlobalTheory.T.archimedean_local_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:49:34.608284+00:00
-- url     : https://prove2.me/submissions/37dbdcc0-1fee-4305-98f0-2597f45e2fa9

import Mathlib
import Definitions.hex_0a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanLocalIntegral
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_b1.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanLocalIntegralStatement
import Theorems.hex_c6.hex_c3.Thm_GlobalTheory_CompanionTheory_RealArchimedeanCharacter_E5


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
theorem _root_.solution : Ad3.R.E5 := by
  first | exact @GlobalTheory.CompanionTheory.RealArchimedeanCharacter.E5 | exact GlobalTheory.CompanionTheory.RealArchimedeanCharacter.E5 | (intros; apply GlobalTheory.CompanionTheory.RealArchimedeanCharacter.E5 <;> assumption)
end _root_.GlobalTheory.T
