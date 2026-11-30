-- Prove2me | solution 1 for GlobalTheory.T.smooth_operator_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:23:06.719311+00:00
-- url     : https://prove2.me/submissions/6d5ee2e0-7405-457a-b1bf-566939a9ae5e

import Mathlib
import Definitions.hex_fd.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothOperatorFacts
import Definitions.hex_f0.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_CalcSteps
import Definitions.hex_4f.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothOperatorFactsStatement
import Theorems.hex_71.hex_44.Thm_GlobalTheory_CompanionTheory_FcSmooth_smoothOp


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
theorem _root_.solution : PositivityTheory.RgBcC.Fc.SmoothOp := by
  first | exact @GlobalTheory.CompanionTheory.FcSmooth.smoothOp | exact GlobalTheory.CompanionTheory.FcSmooth.smoothOp | (intros; apply GlobalTheory.CompanionTheory.FcSmooth.smoothOp <;> assumption)
end _root_.GlobalTheory.T
