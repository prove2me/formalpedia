-- Prove2me | solution 1 for GlobalTheory.T.rankin_selberg_unfolding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:03:16.295595+00:00
-- url     : https://prove2.me/submissions/d4db0031-33f7-4794-bbb2-816155a5f105

import Mathlib
import Definitions.hex_73.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergUnfolding
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1a.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergUnfoldingStatement
import Theorems.hex_7e.hex_19.Thm_GlobalTheory_CompanionTheory_BottomRowCoordinates_g3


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
theorem _root_.solution : Ad3.R.G2a → Ad3.R.G2b → Ad3.R.G3a → Ad3.R.G3 := by
  first | exact @GlobalTheory.CompanionTheory.BottomRowCoordinates.g3 | exact GlobalTheory.CompanionTheory.BottomRowCoordinates.g3 | (intros; apply GlobalTheory.CompanionTheory.BottomRowCoordinates.g3 <;> assumption)
end _root_.GlobalTheory.T
