-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FourB_contDiffAt_flagTerm_7121e99376cb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:53:28.273329+00:00
-- url     : https://prove2.me/submissions/8a6d9378-0468-4843-b781-76f3c607048b

import Mathlib
import Definitions.hex_d7.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_Statements
import Definitions.hex_3a.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_FlagPsDeriv
import Definitions.hex_ea.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PFlagWeightLevi
import Theorems.hex_12.hex_20.Thm_P2M_GroundTheory_Heights__Heights_FourB_contDiff_factor_240d0b9df1f0
import Theorems.hex_21.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_FourB_contDiffAt_flagPs_0c6d549abc53
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FourB
open ReciprocityTheory.AnForm
noncomputable section
namespace GroundTheory.Heights₂.Heights.FourB
theorem _root_.solution (f N p : ℕ) (lam : Fin f → Fin N → ℝ) (j : Fin f × Fin N) :
    ContDiffAt ℝ 2 (flagTerm f N p lam j) 0 := by
  unfold flagTerm
  by_cases h : j.2.val + 1 < N
  · simp only [h, dif_pos]
    exact contDiffAt_const.mul (contDiffAt_flagPs p _ h.le (contDiff_factor j.1) rfl)
  · simp only [h, dif_neg, not_false_eq_true]
    exact contDiffAt_const
end GroundTheory.Heights₂.Heights.FourB
