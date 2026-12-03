-- Prove2me | solution 2 for ReciprocityTheory.DiscreteGroups.LocalClassField.valueGroup_eq_zmultiples_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:30:24.09622+00:00
-- url     : https://prove2.me/submissions/5e9e442d-a35e-40f5-8781-5c8f54d26db8

import Definitions.hex_a4.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsA
import Definitions.hex_a9.hex_2b.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsB
import Theorems.hex_c5.hex_41.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_real_subgroup_eq_zmultiples
import Theorems.hex_b6.hex_87.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_one_mem_valueGroup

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
theorem _root_.solution (he : 0 < eK p K) :
    valueGroup p K = AddSubgroup.zmultiples ((eK p K : ℝ)⁻¹) :=
  real_subgroup_eq_zmultiples _ (one_mem_valueGroup p K) rfl he
end ReciprocityTheory.DiscreteGroups.LocalClassField
