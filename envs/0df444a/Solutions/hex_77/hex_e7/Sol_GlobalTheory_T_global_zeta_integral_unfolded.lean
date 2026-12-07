-- Prove2me | solution 1 for GlobalTheory.T.global_zeta_integral_unfolded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:13:37.456439+00:00
-- url     : https://prove2.me/submissions/af193e1e-9cd3-4ec2-9438-82fc0eabf418

import Mathlib
import Definitions.hex_62.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalZetaIntegralUnfolded
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_60.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalZetaIntegralUnfoldedStatement
import Theorems.hex_39.hex_11.Thm_GlobalTheory_CompanionTheory_RankinUnfold_unfolding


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
theorem _root_.solution : Ad3.R.G2c → Ad3.R.G3 → Ad3.R.G3a → Ad3.R.G5 := by
  first | exact @GlobalTheory.CompanionTheory.RankinUnfold.unfolding | exact GlobalTheory.CompanionTheory.RankinUnfold.unfolding | (intros; apply GlobalTheory.CompanionTheory.RankinUnfold.unfolding <;> assumption)
end _root_.GlobalTheory.T
