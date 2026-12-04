-- Prove2me | solution 2 for ReciprocityTheory.DiscreteGroups.LocalClassField.vOn_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:48:52.32126+00:00
-- url     : https://prove2.me/submissions/dd34b38d-80ee-4aa4-afd2-1e9233c10c7f

import Definitions.hex_a4.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsA
import Definitions.hex_a9.hex_2b.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsB
import Theorems.hex_cd.hex_42.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_eK_pos
import Theorems.hex_69.hex_61.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_vOn_surjective_of_pos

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
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) : Function.Surjective (vOn p K) :=
  vOn_surjective_of_pos p K (eK_pos p K hK)
end ReciprocityTheory.DiscreteGroups.LocalClassField
