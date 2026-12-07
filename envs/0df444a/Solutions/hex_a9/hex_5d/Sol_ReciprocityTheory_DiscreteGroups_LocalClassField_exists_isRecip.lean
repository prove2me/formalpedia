-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.exists_isRecip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:56:51.218513+00:00
-- url     : https://prove2.me/submissions/63b17a46-bb6a-4df8-82ab-2129b6cf937d

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
import Definitions.hex_a6.hex_6f.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecUnr
import Definitions.hex_3c.hex_e8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclic
import Definitions.hex_dc.hex_b6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecFunct
import Definitions.hex_02.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GabLim
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_68.hex_bc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecAbC
import Definitions.hex_96.hex_81.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecAbA
import Definitions.hex_07.hex_57.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_PairKEqZeroOfMemNormGrp
import Theorems.hex_31.hex_f0.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_eval
import Theorems.hex_b3.hex_6b.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_pairK_add
import Theorems.hex_c2.hex_87.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_pairK_zero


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
variable {p K L}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (hL : IsAbLK p K L) (a : Kˣ) : ∃ g : GK p K, IsRecip p K L a g :=
  exists_eval hL
    { toFun := fun χ => pairK p K a χ
      map_zero' := pairK_zero a
      map_add' := pairK_add a }
end ReciprocityTheory.DiscreteGroups.LocalClassField
