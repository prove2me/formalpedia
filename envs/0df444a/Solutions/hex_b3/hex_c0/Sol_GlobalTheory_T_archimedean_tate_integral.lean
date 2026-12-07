-- Prove2me | solution 1 for GlobalTheory.T.archimedean_tate_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:30:02.421487+00:00
-- url     : https://prove2.me/submissions/26801d7a-1e20-41ac-b706-88fe3b93b185

import Mathlib
import Definitions.hex_30.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanTateIntegral
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_3d.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanTateIntegralStatement
import Theorems.hex_12.hex_ae.Thm_GlobalTheory_CompanionTheory_RealTateConv_tateInt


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
theorem _root_.solution : Ad3.LR.C.TateInt := by
  first | exact @GlobalTheory.CompanionTheory.RealTateConv.tateInt | exact GlobalTheory.CompanionTheory.RealTateConv.tateInt | (intros; apply GlobalTheory.CompanionTheory.RealTateConv.tateInt <;> assumption)
end _root_.GlobalTheory.T
