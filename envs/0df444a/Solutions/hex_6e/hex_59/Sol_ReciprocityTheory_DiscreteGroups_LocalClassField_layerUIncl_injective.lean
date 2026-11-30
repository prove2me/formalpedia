-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.layerUIncl_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:55:23.124552+00:00
-- url     : https://prove2.me/submissions/b617990c-1d57-415e-b848-a3051bbc496e

import Definitions.hex_1b.hex_8c.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsD
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_2d.hex_38.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsE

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
variable (p : ℕ) [Fact p.Prime] {K L : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution [(subG p K L).Normal] : Function.Injective (layerUIncl p K L).u := by
  intro x y hxy
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : (layer p K L).V => z.1) hxy
end ReciprocityTheory.DiscreteGroups.LocalClassField
