-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.vbar_pUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:32:41.396048+00:00
-- url     : https://prove2.me/submissions/80f2d56e-5ef1-463d-b749-2a67438ec1c1

import Definitions.hex_a4.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsA
import Definitions.hex_a9.hex_2b.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsB
import Theorems.hex_5e.hex_89.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_logb_norm_p

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh
noncomputable section
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution : vbar p (pUnit p) = 1 := by
  rw [vbar_apply]
  show - Real.logb p ‖(p : PadicAlgCl p)‖ = 1
  rw [logb_norm_p, neg_neg]
end ReciprocityTheory.DiscreteGroups.LocalClassField
