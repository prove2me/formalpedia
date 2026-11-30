-- Prove2me | solution 1 for GlobalTheory.T.kernel_localization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:56:48.844144+00:00
-- url     : https://prove2.me/submissions/8ab7472f-92b2-4bcc-8c68-b1505b3b6e16

import Mathlib
import Definitions.hex_fa.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelLocalization
import Definitions.hex_f0.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_CalcSteps
import Definitions.hex_ff.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelLocalizationStatement
import Theorems.hex_ad.hex_19.Thm_GlobalTheory_CompanionTheory_WaveLoc_kerLoc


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
theorem _root_.solution : PositivityTheory.RgBcC.Fc.KerLoc := by
  first | exact @GlobalTheory.CompanionTheory.WaveLoc.kerLoc | exact GlobalTheory.CompanionTheory.WaveLoc.kerLoc | (intros; apply GlobalTheory.CompanionTheory.WaveLoc.kerLoc <;> assumption)
end _root_.GlobalTheory.T
