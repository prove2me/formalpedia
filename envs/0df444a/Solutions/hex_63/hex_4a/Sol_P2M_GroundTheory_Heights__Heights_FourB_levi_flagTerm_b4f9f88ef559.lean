-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FourB_levi_flagTerm_b4f9f88ef559
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:18:14.294401+00:00
-- url     : https://prove2.me/submissions/83c9086e-3a22-4e1d-97d9-2373aa57dca4

import Mathlib
import Definitions.hex_d7.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_Statements
import Definitions.hex_3a.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_FlagPsDeriv
import Definitions.hex_ea.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PFlagWeightLevi
import Theorems.hex_48.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_FourB_contDiffAt_flagTerm_7121e99376cb
import Theorems.hex_72.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_FourB_tailSum_I_8ea835382baa
import Theorems.hex_4f.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_FourB_deriv_deriv_term_e0faee39c19e
import Theorems.hex_31.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_FourB_levi_eq_deriv_deriv_1a5664901ce5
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
theorem _root_.solution (f N p : ℕ) (lam : Fin f → Fin N → ℝ) (j : Fin f × Fin N)
    (w : (Σ _ : Fin f, LowerPair N) → ℂ) :
    levi (flagTerm f N p lam j) 0 w = if h : j.2.val + 1 < N then
      (lam j.1 j.2 - lam j.1 ⟨j.2.val + 1, h⟩) * tailSum p (j.2.val + 1)
        (lowerMatrix fun q => w ⟨j.1, q⟩) else 0 := by
  rw [levi_eq_deriv_deriv (contDiffAt_flagTerm f N p lam j) w]
  by_cases h : j.2.val + 1 < N
  · simp only [flagTerm, h, dif_pos]
    rw [deriv_deriv_term, deriv_deriv_term,
      show (fun q => (Complex.I • w) ⟨j.1, q⟩) = Complex.I • (fun q => w ⟨j.1, q⟩) from rfl,
      tailSum_I]
    ring
  · simp only [flagTerm, h, dif_neg, not_false_eq_true]
    simp
end GroundTheory.Heights₂.Heights.FourB
