-- Prove2me | solution 1 for GlobalTheory.T.length_function_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:56:55.447993+00:00
-- url     : https://prove2.me/submissions/19da12e8-e672-428d-bd57-d0d2868ea651

import Mathlib
import Definitions.hex_58.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionCompact
import Definitions.hex_34.hex_0a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_IntSmooth
import Definitions.hex_fb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionCompactStatement
import Theorems.hex_38.hex_56.Thm_GlobalTheory_CompanionTheory_LgBound_lgCpt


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
theorem _root_.solution : PositivityTheory.RgBcC.VC.LgCpt := by
  first | exact @GlobalTheory.CompanionTheory.LgBound.lgCpt | exact GlobalTheory.CompanionTheory.LgBound.lgCpt | (intros; apply GlobalTheory.CompanionTheory.LgBound.lgCpt <;> assumption)
end _root_.GlobalTheory.T
