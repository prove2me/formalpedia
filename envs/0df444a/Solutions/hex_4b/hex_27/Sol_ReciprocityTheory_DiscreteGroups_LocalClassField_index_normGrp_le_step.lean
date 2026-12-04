-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.index_normGrp_le_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:59:17.989252+00:00
-- url     : https://prove2.me/submissions/eb48b1fc-3e47-4554-944c-6989abbf0f00

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
import Definitions.hex_3c.hex_e8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclic
import Definitions.hex_dc.hex_b6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecFunct
import Definitions.hex_02.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GabLim
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_68.hex_bc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecAbC
import Theorems.hex_96.hex_6f.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_index_normGrp_tower_le
import Theorems.hex_84.hex_dd.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsAbLK_base
import Theorems.hex_3b.hex_10.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_cyclic_of_char
import Theorems.hex_34.hex_d5.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_degLK_mul
import Theorems.hex_b5.hex_a7.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_degLK_pos
import Theorems.hex_17.hex_06.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_field_of_char
import Theorems.hex_5b.hex_ae.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_index_normGrp_cyclic
import Theorems.hex_2f.hex_8f.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_normal_of_char
import Theorems.hex_fa.hex_41.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_subG_le_iff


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
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) (hL : IsAbLK p K L) (g : GK p K) (χ : charGrp (GK p K))
    (hχ : TrivOn p K L χ) (hg : χ.1 (Additive.ofMul g) ≠ 0) :
    ∃ M : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] M ∧ IsAbLK p M L ∧ degLK p M L < degLK p K L ∧
      degLK p K L = degLK p K M * degLK p M L ∧ (normGrp p K L).index ≤ (normGrp p M L).index * degLK p K M := by
  obtain ⟨M, hKM, hM, hMχ⟩ := exists_field_of_char hK χ
  have hn := normal_of_char χ hMχ
  obtain ⟨g₀, hg₀⟩ := cyclic_of_char hM χ hMχ
  have hML : M ≤ L := by
    have := (subG_le_iff (L' := L) hKM).1 fun s hs => (hMχ s).1 (hχ s hs)
    rwa [sup_eq_right.2 hL.le] at this
  have hdeg := degLK_mul hKM hML
  have h1 : degLK p K M ≠ 1 := fun h1 => by
    have : subG p K M = ⊤ := Subgroup.index_eq_one.1 h1
    exact hg ((hMχ g).2 (this ▸ Subgroup.mem_top g))
  have h2 : 1 < degLK p K M := lt_of_le_of_ne (degLK_pos hM) (Ne.symm h1)
  refine ⟨M, hM, hL.base hKM hML, ?_, hdeg, ?_⟩
  · rw [hdeg]
    exact lt_mul_of_one_lt_left (degLK_pos hL.fin) h2
  · rw [← index_normGrp_cyclic hK hM hKM g₀ hg₀]
    exact index_normGrp_tower_le hM hL.fin hKM hML
end ReciprocityTheory.DiscreteGroups.LocalClassField
