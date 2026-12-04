-- Prove2me | solution 1 for GlobalTheory.T.finite_kernel_compact_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:12:56.202269+00:00
-- url     : https://prove2.me/submissions/e5b06d4d-87fd-4d21-888d-e41a34091260

import Mathlib
import Definitions.hex_93.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralPointsOpenCompact
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_61.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralPointsOpenCompactStatement
import Theorems.hex_05.hex_96.Thm_GlobalTheory_CompanionTheory_IntegralPoints_kfOC
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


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
theorem _root_.solution : PositivityTheory.Rg.BcB.G8.KfOC := by
  first | exact @GlobalTheory.CompanionTheory.IntegralPoints.kfOC | exact GlobalTheory.CompanionTheory.IntegralPoints.kfOC | (intros; apply GlobalTheory.CompanionTheory.IntegralPoints.kfOC <;> assumption)
end _root_.GlobalTheory.T
