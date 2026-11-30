-- Prove2me | solution 1 for GlobalTheory.T.psi_polar_decomposition_equivariance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:11:39.422444+00:00
-- url     : https://prove2.me/submissions/bd6525d3-a38e-4539-b036-b316efb6d3f9

import Mathlib
import Definitions.hex_09.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiPolarDecompositionEquivariance
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_b5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiPolarDecompositionEquivarianceStatement
import Theorems.hex_eb.hex_91.Thm_GlobalTheory_Dec_psiPolar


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
theorem _root_.solution : PsiPolar := by
  first | exact @GlobalTheory.Dec.psiPolar | exact GlobalTheory.Dec.psiPolar | (intros; apply GlobalTheory.Dec.psiPolar <;> assumption)
end _root_.GlobalTheory.T
