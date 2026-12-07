-- Prove2me | solution 1 for GlobalTheory.T.unfolding_mirabolic_cosets_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:07:43.744489+00:00
-- url     : https://prove2.me/submissions/f9c5cd8a-0c66-4e92-a617-4d173c5ccdad

import Mathlib
import Definitions.hex_96.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingMirabolicCosetsStatement
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_d2.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingMirabolicCosetsStatementStatement
import Theorems.hex_47.hex_80.Thm_GlobalTheory_CompanionTheory_RSUnfold_unfolding_mirabolic_cosets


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
theorem _root_.solution : Ad3.R.G2b := by
  first | exact @GlobalTheory.CompanionTheory.RSUnfold.unfolding_mirabolic_cosets | exact GlobalTheory.CompanionTheory.RSUnfold.unfolding_mirabolic_cosets | (intros; apply GlobalTheory.CompanionTheory.RSUnfold.unfolding_mirabolic_cosets <;> assumption)
end _root_.GlobalTheory.T
