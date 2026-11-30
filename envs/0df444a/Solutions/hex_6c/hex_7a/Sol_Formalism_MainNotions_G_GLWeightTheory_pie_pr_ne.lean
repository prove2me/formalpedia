-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.pie_pr_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:36:18.12546+00:00
-- url     : https://prove2.me/submissions/d6e0ed8a-14cf-47d1-b408-d5ea79b32270

import Definitions.hex_ad.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PieAltApply
import Definitions.hex_a3.hex_d6.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PositivityConditionHolds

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
theorem _root_.solution {n : ℕ} {j : Fin n} (h : 0 < j.val) : pie_pr j ≠ j := by
  intro hc
  have h2 : j.val - 1 = j.val := congrArg Fin.val hc
  omega
end Formalism.MainNotions.G.GLWeightTheory
