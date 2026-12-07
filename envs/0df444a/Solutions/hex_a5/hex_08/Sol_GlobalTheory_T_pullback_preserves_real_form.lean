-- Prove2me | solution 1 for GlobalTheory.T.pullback_preserves_real_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T19:35:39.328485+00:00
-- url     : https://prove2.me/submissions/a7358dea-b7fa-4b55-8cad-52032159a755

import Mathlib
import Definitions.hex_59.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesRealForm
import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_a3.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesRealFormStatement
import Theorems.hex_68.hex_67.Thm_GlobalTheory_CxForm_RealPull_isReal_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CxForm
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ComplexConjugate
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n m : ℕ) (L : V n →L[ℂ] V m) (α : Alt m), IsReal α → IsReal (pull L α) := by
  first | exact @GlobalTheory.CxForm.RealPull.isReal_pull | exact GlobalTheory.CxForm.RealPull.isReal_pull | (intros; apply GlobalTheory.CxForm.RealPull.isReal_pull <;> assumption)
end _root_.GlobalTheory.T
