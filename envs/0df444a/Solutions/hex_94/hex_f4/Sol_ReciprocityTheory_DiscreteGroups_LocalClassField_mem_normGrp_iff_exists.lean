-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.mem_normGrp_iff_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:08:04.364505+00:00
-- url     : https://prove2.me/submissions/0d5e35ca-0b30-4783-8646-db9a0a70e1a8

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
import Definitions.hex_3c.hex_e8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclic
import Definitions.hex_dc.hex_b6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecFunct
import Definitions.hex_02.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GabLim
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_68.hex_bc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecAbC
import Theorems.hex_04.hex_be.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_ofK_eq
import Theorems.hex_d6.hex_44.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_RecCyc_exists_ofK_eq
import Theorems.hex_3a.hex_a7.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_mem_normGrp_iff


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
theorem _root_.solution (a : Kˣ) :
    a ∈ normGrp p K L ↔ ∃ b : Lˣ, ofK p K (Additive.ofMul a) = normHom p K L (ofK p L (Additive.ofMul b)) := by
  rw [mem_normGrp_iff]
  constructor
  · rintro ⟨y, hy, hya⟩
    obtain ⟨b, rfl⟩ := exists_ofK_eq y hy
    exact ⟨b, hya.symm⟩
  · rintro ⟨b, hb⟩
    exact ⟨_, ofK_mem p L _, hb.symm⟩
end ReciprocityTheory.DiscreteGroups.LocalClassField
