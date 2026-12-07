-- Prove2me | solution 1 for GlobalTheory.CxForm.RealPull.isReal_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T19:33:31.468664+00:00
-- url     : https://prove2.me/submissions/dc278a69-27f1-4d92-9f6f-26533488ff06

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_59.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesRealForm
import Theorems.hex_74.hex_dc.Thm_GlobalTheory_CxForm_RealPull_isReal_iff
import Theorems.hex_d9.hex_37.Thm_GlobalTheory_CxForm_RealPull_swap_pull
import Theorems.hex_2f.hex_e2.Thm_GlobalTheory_CxForm_RealPull_cjCoef_pull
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
set_option autoImplicit false
noncomputable section
open GlobalTheory.CxForm Matrix
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.RealPull
variable {n m : ℕ}
namespace GlobalTheory.CxForm.RealPull
theorem _root_.solution (n m : ℕ) (L : V n →L[ℂ] V m) (α : Alt m) (h : IsReal α) : IsReal (pull L α) := by
  rw [isReal_iff] at h ⊢
  rw [swap_pull, h, cjCoef_pull]
end GlobalTheory.CxForm.RealPull
