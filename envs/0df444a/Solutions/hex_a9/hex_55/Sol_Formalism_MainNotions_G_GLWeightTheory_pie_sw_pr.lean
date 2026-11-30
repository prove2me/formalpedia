-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.pie_sw_pr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:47:49.386377+00:00
-- url     : https://prove2.me/submissions/17c8cb71-e3fa-4b14-9fb2-a3c1d64b6347

import Definitions.hex_ad.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PieAltApply
import Definitions.hex_a3.hex_d6.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PositivityConditionHolds
import Theorems.hex_6c.hex_7a.Thm_Formalism_MainNotions_G_GLWeightTheory_pie_pr_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {n : ℕ} (mu : Fin n → ℕ) {j : Fin n} (h : 0 < j.val) :
    pie_sw mu j (pie_pr j) = mu j - 1 := by
  unfold pie_sw
  first
  | rw [Function.update_of_ne (pie_pr_ne h), Function.update_self]
  | rw [Function.update_noteq (pie_pr_ne h), Function.update_same]
end Formalism.MainNotions.G.GLWeightTheory
