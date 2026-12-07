-- Prove2me | solution 1 for GlobalTheory.T.global_zeta_integral_convergence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:50:08.818246+00:00
-- url     : https://prove2.me/submissions/e3a016be-105b-4bd6-827e-81042687a2b2

import Mathlib
import Definitions.hex_40.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalZetaIntegralConvergence
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_06.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalZetaIntegralConvergenceStatement
import Theorems.hex_01.hex_db.Thm_GlobalTheory_CompanionTheory_RSZeta_functional_equation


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
theorem _root_.solution : Ad3.R.G1a → Ad3.R.G3 → Ad3.R.AdelicThetaPoissonSummation → Ad3.R.G4 := by
  first | exact @GlobalTheory.CompanionTheory.RSZeta.functional_equation | exact GlobalTheory.CompanionTheory.RSZeta.functional_equation | (intros; apply GlobalTheory.CompanionTheory.RSZeta.functional_equation <;> assumption)
end _root_.GlobalTheory.T
