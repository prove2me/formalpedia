-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.logb_norm_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:27:33.056415+00:00
-- url     : https://prove2.me/submissions/46e3d136-c6db-46c1-9b34-7549de4d940f

import Definitions.hex_a4.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsA
import Definitions.hex_a9.hex_2b.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsB
import Theorems.hex_f2.hex_60.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_norm_p
import Theorems.hex_43.hex_ea.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_one_lt_p_real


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
theorem _root_.solution : Real.logb p ‖(p : PadicAlgCl p)‖ = -1 := by
  rw [norm_p, Real.logb_inv, Real.logb_self_eq_one (one_lt_p_real p)]
end ReciprocityTheory.DiscreteGroups.LocalClassField
