-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.exists_le_rpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:49:51.029966+00:00
-- url     : https://prove2.me/submissions/9d11a39b-9a68-439a-8424-edd5f4292c8b

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.GlobalTheoryTheory
theorem _root_.solution (θ : ℝ) (hθ : 0 < θ) (C : ℝ) : ∃ x0 : ℝ, 1 ≤ x0 ∧ ∀ x, x0 ≤ x → C ≤ x ^ θ := by
  refine ⟨(max C 1) ^ (1 / θ), Real.one_le_rpow (le_max_right _ _) (by positivity), fun x hx => ?_⟩
  have h0 : 0 ≤ (max C 1) ^ (1 / θ) := Real.rpow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
  have h1 := Real.rpow_le_rpow h0 hx hθ.le
  rw [← Real.rpow_mul (le_trans zero_le_one (le_max_right _ _)), one_div, inv_mul_cancel₀ hθ.ne',
    Real.rpow_one] at h1
  exact le_trans (le_max_left _ _) h1
end Formalism.MainNotions.GlobalTheoryTheory
