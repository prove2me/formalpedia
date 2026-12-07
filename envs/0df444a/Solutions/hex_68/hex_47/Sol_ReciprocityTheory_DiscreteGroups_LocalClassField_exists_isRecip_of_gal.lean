-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.exists_isRecip_of_gal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:11:58.271124+00:00
-- url     : https://prove2.me/submissions/74acc403-5c12-4a70-8c66-58933348227f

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
import Theorems.hex_c5.hex_1f.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_TrivOn_of_le
import Theorems.hex_d3.hex_a0.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsRecip_of_le
import Theorems.hex_df.hex_c4.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_char_ne_zero
import Theorems.hex_a9.hex_5d.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_isRecip
import Theorems.hex_28.hex_a0.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_field_recipImage
import Theorems.hex_b5.hex_b8.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsAbLK_of_le
import Theorems.hex_27.hex_bc.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_eq_zero_of_pairK_eq_zero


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
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) (hL : IsAbLK p K L) (g : GK p K) : ∃ a : Kˣ, IsRecip p K L a g := by
  obtain ⟨L₀, hL₀, hle, he⟩ := exists_field_recipImage hK hL ⊤
  by_contra hcon
  have hg : g ∉ subG p K L₀ := by
    rw [he]
    rintro ⟨a, -, ha⟩
    exact hcon ⟨a, ha⟩
  obtain ⟨χ, hχ, hne⟩ := exists_char_ne_zero hL₀ g hg
  have h0 : χ = 0 := eq_zero_of_pairK_eq_zero hK χ fun a => by
    obtain ⟨g', hg'⟩ := exists_isRecip hL a
    rw [← hg' χ (hχ.of_le hle)]
    exact hχ g' (he ▸ ⟨a, trivial, hg'⟩)
  exact hne (by rw [h0]; rfl)
end ReciprocityTheory.DiscreteGroups.LocalClassField
