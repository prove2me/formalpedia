-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.index_normGrp_tower_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:32:38.002285+00:00
-- url     : https://prove2.me/submissions/8af45081-63f7-45aa-bbb8-e07e457eb862

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
import Definitions.hex_3c.hex_e8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclic
import Definitions.hex_dc.hex_b6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecFunct
import Definitions.hex_02.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GabLim
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_68.hex_bc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecAbC
import Theorems.hex_ba.hex_f4.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_normUnits
import Theorems.hex_53.hex_28.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_normGrp_eq_range
import Theorems.hex_35.hex_bf.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_normGrp_eq_map
import Theorems.hex_34.hex_3e.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_finiteIndex_normGrp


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
theorem _root_.solution {L' : IntermediateField ℚ_[p] (PadicAlgCl p)} (hL : FiniteDimensional ℚ_[p] L) (hL' : FiniteDimensional ℚ_[p] L')
    (h : K ≤ L) (h' : L ≤ L') :
    (normGrp p K L').index ≤ (normGrp p L L').index * (normGrp p K L).index := by
  obtain ⟨ν, hν⟩ := exists_normUnits hL h
  rw [normGrp_eq_map hL' h h' ν hν, normGrp_eq_range ν hν, Subgroup.index_map]
  have := finiteIndex_normGrp hL hL' h'
  exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.pos_of_ne_zero this.index_ne_zero)
    (Subgroup.index_dvd_of_le le_sup_left))
end ReciprocityTheory.DiscreteGroups.LocalClassField
