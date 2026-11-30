-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.pie_sw_sw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:17:31.79183+00:00
-- url     : https://prove2.me/submissions/4a687352-75e9-4089-8d14-0fa017c37b1e

import Definitions.hex_ad.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PieAltApply
import Definitions.hex_a3.hex_d6.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PositivityConditionHolds
import Theorems.hex_46.hex_f3.Thm_Formalism_MainNotions_G_GLWeightTheory_pie_sw_self
import Theorems.hex_a9.hex_55.Thm_Formalism_MainNotions_G_GLWeightTheory_pie_sw_pr
import Theorems.hex_f0.hex_34.Thm_Formalism_MainNotions_G_GLWeightTheory_pie_sw_other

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
theorem _root_.solution {n : ℕ} (mu : Fin n → ℕ) {j : Fin n} (h : 0 < j.val) (h1 : 1 ≤ mu j) :
    pie_sw (pie_sw mu j) j = mu := by
  funext k
  by_cases hkj : k = j
  · subst hkj
    rw [pie_sw_self, pie_sw_pr mu h]
    omega
  · by_cases hkp : k = pie_pr j
    · subst hkp
      rw [pie_sw_pr _ h, pie_sw_self]
      omega
    · rw [pie_sw_other _ hkj hkp, pie_sw_other _ hkj hkp]
end Formalism.MainNotions.G.GLWeightTheory
