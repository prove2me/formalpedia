-- Prove2me | solution 1 for PositivityTheory.RgFd.psiNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:50:15.757867+00:00
-- url     : https://prove2.me/submissions/6ee1ebf4-5c59-4541-908e-885b9bc0e570

import Definitions.hex_63.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_NormIndOfSteps
import Definitions.hex_08.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormInductionOfEstimates
import Definitions.hex_8a.hex_39.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_FormalDegreeFormula_CoefPow
import Definitions.hex_06.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_ExplicitFunctionSquareIntegrable
import Theorems.hex_aa.hex_ad.Thm_GlobalTheory_CompanionTheory_RgFdNorm_norm_induction_of_estimates
import Theorems.hex_7c.hex_0e.Thm_PositivityTheory_RgFd_coefPow
import Theorems.hex_e5.hex_a3.Thm_PositivityTheory_RgFd_normInd_of_steps
import Theorems.hex_4b.hex_a0.Thm_PositivityTheory_RgFd_psiNorm_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgFd
open PositivityTheory.RgDs
namespace PositivityTheory.RgFd
theorem _root_.solution : PsiNorm := psiNorm_of (normInd_of_steps coefPow GlobalTheory.CompanionTheory.RgFdNorm.norm_induction_of_estimates)
end PositivityTheory.RgFd
