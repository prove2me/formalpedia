-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.layerInf_Kur_mem_BrLK_Kn_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:32:44.853281+00:00
-- url     : https://prove2.me/submissions/3491a5c9-8b74-4844-bfe6-199856d9b613

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_cb.hex_4d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InflationH2InjectiveOfSameRamification
import Definitions.hex_51.hex_0a.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_BrBound
import Definitions.hex_01.hex_02.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InvRes
import Definitions.hex_9b.hex_76.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EqZeroOfMemBrKerOfCoprime
import Definitions.hex_a9.hex_b3.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_FinCoh
import Definitions.hex_ac.hex_53.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_Brauer
import Theorems.hex_46.hex_0b.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Kn_le_Kur
import Theorems.hex_38.hex_72.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_layerInf_layerInfl
import Theorems.hex_99.hex_e3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_layer_inflation_h2_injective
import Theorems.hex_3e.hex_91.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_mem_range_layerInfl_Kn_iff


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
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) {n : ℕ} (hn : 0 < n) (z : (urT p K).H 2) :
    (layerInf p K (MaximalUnramifiedExtension p K)).hom.H 2 z ∈ BrLK p K (Kn p K n) ↔ n • z = 0 := by
  rw [← mem_range_layerInfl_Kn_iff hK hn]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, layer_inflation_h2_injective ((layerInf_layerInfl (Kn_le_Kur hn) 2 y).trans hy)⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, (layerInf_layerInfl (Kn_le_Kur hn) 2 y).symm⟩
end ReciprocityTheory.DiscreteGroups.LocalClassField
