-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FourB_deriv_deriv_term_e0faee39c19e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:07:46.52366+00:00
-- url     : https://prove2.me/submissions/50443bee-1c13-4793-a227-5adf3c7bed05

import Mathlib
import Definitions.hex_d7.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_Statements
import Definitions.hex_3a.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_FlagPsDeriv
import Definitions.hex_ea.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PFlagWeightLevi
import Theorems.hex_38.hex_62.Thm_P2M_GroundTheory_Heights__Heights_FourB_deriv_deriv_flagPs_738815f19103


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FourB
open ReciprocityTheory.AnForm
noncomputable section
namespace GroundTheory.Heights₂.Heights.FourB
theorem _root_.solution {f N : ℕ} (p : ℕ) (c : ℝ) (i : ℕ) (hi : i ≤ N) (τ : Fin f)
    (v : (Σ _ : Fin f, LowerPair N) → ℂ) :
    deriv (deriv fun t : ℝ => c * flagPs N p i hi fun q => (t • v) ⟨τ, q⟩) 0 =
      c * (2 * tailSum p i (lowerMatrix fun q => v ⟨τ, q⟩)) := by
  rw [deriv_const_mul_field', deriv_const_mul_field']
  exact congrArg (c * ·) (deriv_deriv_flagPs p i hi fun q => v ⟨τ, q⟩)
end GroundTheory.Heights₂.Heights.FourB
