-- Prove2me | solution 1 for GlobalTheory.T.rankin_selberg_archimedean_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:12:35.268554+00:00
-- url     : https://prove2.me/submissions/ebc133b6-3031-4c9e-b8de-97a0534ab20f

import Mathlib
import Definitions.hex_ed.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergArchimedeanFactor
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_8b.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergArchimedeanFactorStatement
import Theorems.hex_9e.hex_f0.Thm_GlobalTheory_CompanionTheory_RankinSelberg_x1a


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
theorem _root_.solution : Ad3.R.HalfPlaneAnalyticIdentities := by
  first | exact @GlobalTheory.CompanionTheory.RankinSelberg.x1a | exact GlobalTheory.CompanionTheory.RankinSelberg.x1a | (intros; apply GlobalTheory.CompanionTheory.RankinSelberg.x1a <;> assumption)
end _root_.GlobalTheory.T
