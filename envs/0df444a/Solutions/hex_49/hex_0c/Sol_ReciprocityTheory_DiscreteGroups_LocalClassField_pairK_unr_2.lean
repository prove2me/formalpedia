-- Prove2me | solution 2 for ReciprocityTheory.DiscreteGroups.LocalClassField.pairK_unr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:19:14.507888+00:00
-- url     : https://prove2.me/submissions/afa8b96f-37b6-43eb-905f-c5ce9135ff0d

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
import Definitions.hex_cb.hex_4d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InflationH2InjectiveOfSameRamification
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_a6.hex_6f.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecUnr
import Theorems.hex_27.hex_4f.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_pairK_unit_unr
import Theorems.hex_56.hex_7d.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_pairK_uniformiser_unr
import Theorems.hex_25.hex_a8.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_vK_eq_one
import Theorems.hex_d7.hex_90.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_mem_UK_iff
import Theorems.hex_7e.hex_7d.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_pairK_inv
import Theorems.hex_c4.hex_c5.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_pairK_mul
import Theorems.hex_55.hex_6a.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_pairK_pow
import Theorems.hex_d1.hex_3c.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_vK_inv
import Theorems.hex_30.hex_ca.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_vK_zpow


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
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) (a : Kˣ) (χ : charGrp (GK p K)) (hχ : TrivOn p K (MaximalUnramifiedExtension p K) χ) :
    pairK p K a χ = vK p K a • χ.1 (Additive.ofMul (frobK p K)) := by
  obtain ⟨π, hπ⟩ := exists_vK_eq_one p K hK
  have hzpow : ∀ n : ℤ, pairK p K (π ^ n) χ = n • pairK p K π χ := by
    intro n
    obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [zpow_natCast, pairK_pow, natCast_zsmul]
    · rw [zpow_neg, zpow_natCast, pairK_inv, pairK_pow, neg_smul, natCast_zsmul]
  have hu : a * (π ^ vK p K a)⁻¹ ∈ UK p K := by
    rw [mem_UK_iff p K hK, vK_mul, vK_inv, vK_zpow, hπ]
    ring
  have ha : a = a * (π ^ vK p K a)⁻¹ * π ^ vK p K a := by rw [inv_mul_cancel_right]
  conv_lhs => rw [ha]
  rw [pairK_mul, pairK_unit_unr hK _ hu χ hχ, zero_add, hzpow, pairK_uniformiser_unr hK π hπ χ hχ]
end ReciprocityTheory.DiscreteGroups.LocalClassField
