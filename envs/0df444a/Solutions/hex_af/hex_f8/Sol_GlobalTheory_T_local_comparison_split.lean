-- Prove2me | solution 1 for GlobalTheory.T.local_comparison_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T03:59:19.545434+00:00
-- url     : https://prove2.me/submissions/07f1ecc6-884f-4dcb-b484-218aa18d15de

import Mathlib
import Definitions.hex_f0.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalComparisonSplit
import Definitions.hex_12.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_LocCompareSplit
import Definitions.hex_ff.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalComparisonSplitStatement
import Theorems.hex_7e.hex_45.Thm_GlobalTheory_CompanionTheory_LcSplit_locCompareSplit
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
theorem _root_.solution : PositivityTheory.Rg.BcB.G8.Fin.LocCompareSplit := by
  first | exact @GlobalTheory.CompanionTheory.LcSplit.locCompareSplit | exact GlobalTheory.CompanionTheory.LcSplit.locCompareSplit | (intros; apply GlobalTheory.CompanionTheory.LcSplit.locCompareSplit <;> assumption)
end _root_.GlobalTheory.T
