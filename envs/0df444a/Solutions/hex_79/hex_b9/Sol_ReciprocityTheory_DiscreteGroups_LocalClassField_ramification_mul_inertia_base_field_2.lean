-- Prove2me | solution 2 for ReciprocityTheory.DiscreteGroups.LocalClassField.ramification_mul_inertia_base_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:40:19.481156+00:00
-- url     : https://prove2.me/submissions/9c84a7dc-1627-4bf7-b1b7-1779456a7847

import Mathlib
import Definitions.hex_0e.hex_5f.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CycDefs
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_02.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GabLim
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_5b.hex_cd.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CycFieldA
import Theorems.hex_fe.hex_14.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_finiteDimensional_base_field
import Theorems.hex_a4.hex_33.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_eK_mul_fK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution : eK p (Q0 p) * fK p (Q0 p) = 1 := by
  rw [eK_mul_fK p (Q0 p) finiteDimensional_base_field]
  exact IntermediateField.finrank_bot
end ReciprocityTheory.DiscreteGroups.LocalClassField
