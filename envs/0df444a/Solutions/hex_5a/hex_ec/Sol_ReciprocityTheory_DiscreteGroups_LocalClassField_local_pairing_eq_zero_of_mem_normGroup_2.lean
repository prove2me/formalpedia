-- Prove2me | solution 2 for ReciprocityTheory.DiscreteGroups.LocalClassField.local_pairing_eq_zero_of_mem_normGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:52:48.092362+00:00
-- url     : https://prove2.me/submissions/613ed57b-1d47-4706-953b-3fa3140c47c2

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
import Definitions.hex_3c.hex_e8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclic
import Definitions.hex_dc.hex_b6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecFunct
import Definitions.hex_02.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GabLim
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_68.hex_bc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecAbC
import Theorems.hex_94.hex_f4.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_mem_normGrp_iff_exists
import Theorems.hex_79.hex_21.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_resChar_eq_zero
import Theorems.hex_0b.hex_93.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_pairK_norm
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
open scoped commutatorElement
variable {p : ℕ} [Fact p.Prime] {K L : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) (hL : FiniteDimensional ℚ_[p] L) (h : K ≤ L) (a : Kˣ)
    (ha : a ∈ normGrp p K L) (χ : charGrp (GK p K)) (hχ : TrivOn p K L χ) : pairK p K a χ = 0 := by
  obtain ⟨b, hb⟩ := (mem_normGrp_iff_exists a).1 ha
  rw [pairK_norm hK hL h b a hb χ, resChar_eq_zero h χ hχ, pairK_zero]
end ReciprocityTheory.DiscreteGroups.LocalClassField
