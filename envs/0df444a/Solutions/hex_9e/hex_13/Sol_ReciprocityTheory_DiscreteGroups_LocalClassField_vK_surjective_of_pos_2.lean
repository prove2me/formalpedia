-- Prove2me | solution 2 for ReciprocityTheory.DiscreteGroups.LocalClassField.vK_surjective_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:40:37.392627+00:00
-- url     : https://prove2.me/submissions/ada83af3-76f6-40da-a70c-0ee7fe5a1f6b

import Definitions.hex_a4.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsA
import Definitions.hex_a9.hex_2b.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsB
import Theorems.hex_69.hex_61.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_vOn_surjective_of_pos
import Theorems.hex_fb.hex_72.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_vK_unitOf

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
theorem _root_.solution (he : 0 < eK p K) : Function.Surjective (vK p K) := fun n => by
  obtain ⟨x, hx⟩ := vOn_surjective_of_pos p K he n
  exact ⟨unitOf p K x, by rw [vK_unitOf, hx]⟩
end ReciprocityTheory.DiscreteGroups.LocalClassField
