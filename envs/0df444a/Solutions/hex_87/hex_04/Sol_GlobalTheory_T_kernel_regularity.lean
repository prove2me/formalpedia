-- Prove2me | solution 1 for GlobalTheory.T.kernel_regularity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:41:46.998177+00:00
-- url     : https://prove2.me/submissions/136b48aa-ee65-448f-8385-400f1027a72f

import Mathlib
import Definitions.hex_33.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelRegularity
import Definitions.hex_f0.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_CalcSteps
import Definitions.hex_ac.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelRegularityStatement
import Theorems.hex_3c.hex_b4.Thm_GlobalTheory_CompanionTheory_KerFc_kerCore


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
theorem _root_.solution : PositivityTheory.RgBcC.Fc.KerCore := by
  first | exact @GlobalTheory.CompanionTheory.KerFc.kerCore | exact GlobalTheory.CompanionTheory.KerFc.kerCore | (intros; apply GlobalTheory.CompanionTheory.KerFc.kerCore <;> assumption)
end _root_.GlobalTheory.T
