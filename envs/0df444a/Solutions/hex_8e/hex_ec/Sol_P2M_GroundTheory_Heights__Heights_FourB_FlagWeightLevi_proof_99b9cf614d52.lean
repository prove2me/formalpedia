-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FourB_FlagWeightLevi_proof_99b9cf614d52
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:24:48.005376+00:00
-- url     : https://prove2.me/submissions/1532916e-6d68-4db8-af67-4f8743defbcf

import Mathlib
import Definitions.hex_d7.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_Statements
import Definitions.hex_3a.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_FlagPsDeriv
import Definitions.hex_ea.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PFlagWeightLevi
import Theorems.hex_97.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_FourB_flagWeightProd_eq_375a2ae8e4a3
import Theorems.hex_48.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_FourB_contDiffAt_flagTerm_7121e99376cb
import Theorems.hex_63.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FourB_levi_flagTerm_b4f9f88ef559
import Theorems.hex_11.hex_90.Thm_P2M_GroundTheory_Heights__Heights_FourB_sum_steps_eq_rootPairing_ba53cdb7f981
import Theorems.hex_1b.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_FourB_levi_finset_sum_e74cda080f38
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
namespace FlagWeightLevi
theorem _root_.solution : FlagWeightLevi.Statement := by
  intro f N p lam w
  rw [flagWeightProd_eq,
    levi_finset_sum _ _ (fun j _ => contDiffAt_flagTerm f N p lam j)]
  simp only [levi_flagTerm]
  rw [Fintype.sum_prod_type, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun τ _ => ?_
  exact sum_steps_eq_rootPairing N p (lam τ) (fun q => w ⟨τ, q⟩)
end FlagWeightLevi
end GroundTheory.Heights₂.Heights.FourB
