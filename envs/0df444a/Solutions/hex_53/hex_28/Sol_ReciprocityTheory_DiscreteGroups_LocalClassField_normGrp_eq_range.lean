-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.normGrp_eq_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:15:43.183213+00:00
-- url     : https://prove2.me/submissions/d1216ce0-d3d3-4692-b7d0-6d8cd60860a5

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
import Definitions.hex_3c.hex_e8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclic
import Definitions.hex_dc.hex_b6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecFunct
import Definitions.hex_02.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GabLim
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_68.hex_bc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecAbC
import Theorems.hex_47.hex_28.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_ofK_injective
import Theorems.hex_94.hex_f4.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_mem_normGrp_iff_exists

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
open scoped commutatorElement
variable {p : ℕ} [Fact p.Prime] {K L : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (ν : Lˣ →* Kˣ)
    (hν : ∀ b, ofK p K (Additive.ofMul (ν b)) = normHom p K L (ofK p L (Additive.ofMul b))) :
    normGrp p K L = ν.range := by
  ext a
  rw [mem_normGrp_iff_exists, MonoidHom.mem_range]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, Additive.ofMul.injective (ofK_injective ((hν b).trans hb.symm))⟩
  · rintro ⟨b, rfl⟩
    exact ⟨b, hν b⟩
end ReciprocityTheory.DiscreteGroups.LocalClassField
