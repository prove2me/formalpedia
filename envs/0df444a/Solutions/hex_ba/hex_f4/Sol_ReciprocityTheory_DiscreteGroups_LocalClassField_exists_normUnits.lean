-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.exists_normUnits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:10:45.254065+00:00
-- url     : https://prove2.me/submissions/7057ab3c-a7b5-44ef-beb6-6c5c25039d44

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
import Definitions.hex_3c.hex_e8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclic
import Definitions.hex_dc.hex_b6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecFunct
import Definitions.hex_02.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GabLim
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_68.hex_bc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecAbC
import Theorems.hex_47.hex_28.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_ofK_injective
import Theorems.hex_04.hex_be.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_ofK_eq
import Theorems.hex_d6.hex_44.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_RecCyc_exists_ofK_eq
import Theorems.hex_0c.hex_a6.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_normHom_mem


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
theorem _root_.solution (hL : FiniteDimensional ℚ_[p] L) (h : K ≤ L) :
    ∃ ν : Lˣ →* Kˣ, ∀ b, ofK p K (Additive.ofMul (ν b)) = normHom p K L (ofK p L (Additive.ofMul b)) := by
  choose ν hν using fun b : Lˣ => exists_ofK_eq _ (normHom_mem hL h _ (ofK_mem p L (Additive.ofMul b)))
  refine ⟨MonoidHom.mk' ν fun a b => ?_, hν⟩
  apply Additive.ofMul.injective
  apply ofK_injective (p := p) (K := K)
  rw [hν, ofMul_mul, ofMul_mul, map_add, map_add, map_add, hν, hν]
end ReciprocityTheory.DiscreteGroups.LocalClassField
