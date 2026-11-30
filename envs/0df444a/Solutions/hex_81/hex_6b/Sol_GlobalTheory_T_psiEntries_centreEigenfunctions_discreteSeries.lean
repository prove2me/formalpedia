-- Prove2me | solution 1 for GlobalTheory.T.psiEntries_centreEigenfunctions_discreteSeries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:35:08.678317+00:00
-- url     : https://prove2.me/submissions/0e0fac37-88d4-4117-84e9-4dda5ba1be53

import Mathlib
import Definitions.hex_b4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesCentreEigenfunctionsDiscreteSeries
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_52.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesCentreEigenfunctionsDiscreteSeriesStatement
import Theorems.hex_5b.hex_ad.Thm_GlobalTheory_Dec_PsiEig_psiEigen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Dec
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PsiEigen := by
  first | exact @GlobalTheory.Dec.PsiEig.psiEigen | exact GlobalTheory.Dec.PsiEig.psiEigen | (intros; apply GlobalTheory.Dec.PsiEig.psiEigen <;> assumption)
end _root_.GlobalTheory.T
