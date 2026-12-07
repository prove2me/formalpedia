-- Prove2me | solution 1 for GlobalTheory.T.holomorphicDel_pullback_fderiv_form_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T19:48:09.270509+00:00
-- url     : https://prove2.me/submissions/52978446-f1b9-4ab2-bda8-3e5d0061075e

import Mathlib
import Definitions.hex_37.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicDelPullbackFderivFormEqZero
import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_7d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFormsMulClosed
import Definitions.hex_54.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelAtEqSumDOne
import Definitions.hex_c8.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicDelPullbackFderivFormEqZeroStatement
import Theorems.hex_13.hex_3f.Thm_GlobalTheory_CxForm_DelVanish_delAt_pull_fderiv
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
open Set Matrix MeasureTheory Filter Topology
open GlobalTheory.HermFrame
open scoped ComplexOrder ContDiff ComplexConjugate
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n : ℕ} {φ : ReciprocityTheory.L2DbarEstimates.V n → ReciprocityTheory.L2DbarEstimates.V n} {v : ReciprocityTheory.L2DbarEstimates.V n}, ContDiffAt ℂ 2 φ v → ∀ γ : GlobalTheory.CxForm.Alt n, GlobalTheory.CxForm.delAt (fun w => GlobalTheory.CxForm.pull (fderiv ℂ φ w) γ) v = 0 := by
  first | exact @GlobalTheory.CxForm.DelVanish.delAt_pull_fderiv | exact GlobalTheory.CxForm.DelVanish.delAt_pull_fderiv | (intros; apply GlobalTheory.CxForm.DelVanish.delAt_pull_fderiv <;> assumption)
end _root_.GlobalTheory.T
