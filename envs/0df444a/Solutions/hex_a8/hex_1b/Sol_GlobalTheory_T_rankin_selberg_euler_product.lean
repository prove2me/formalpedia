-- Prove2me | solution 1 for GlobalTheory.T.rankin_selberg_euler_product
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:12:36.975483+00:00
-- url     : https://prove2.me/submissions/aeee9b85-7c22-4de8-902f-43475896ac75

import Mathlib
import Definitions.hex_b8.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergEulerProduct
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_65.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergEulerProductStatement
import Theorems.hex_fb.hex_57.Thm_GlobalTheory_CompanionTheory_RankinSelberg_Unfolded_e6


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
theorem _root_.solution : Ad3.Loc2 → Ad3.R.B0 → Ad3.R.A10 → Ad3.R.E2 → Ad3.R.E3 → Ad3.R.E5 → Ad3.R.UnramifiedEulerProductIntegral → Ad3.R.F2 → Ad3.R.E6 := by
  first | exact @GlobalTheory.CompanionTheory.RankinSelberg.Unfolded.e6 | exact GlobalTheory.CompanionTheory.RankinSelberg.Unfolded.e6 | (intros; apply GlobalTheory.CompanionTheory.RankinSelberg.Unfolded.e6 <;> assumption)
end _root_.GlobalTheory.T
