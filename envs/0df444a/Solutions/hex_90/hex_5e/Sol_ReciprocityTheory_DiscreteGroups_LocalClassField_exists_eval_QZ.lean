-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.exists_eval_QZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:26:09.721933+00:00
-- url     : https://prove2.me/submissions/515acf90-a767-403f-ae24-8c505286d347

import Mathlib
import Definitions.hex_5f.hex_8a.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_QZDefs
import Definitions.hex_96.hex_81.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecAbA
import Theorems.hex_cd.hex_c8.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_hom_QZ_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 Function
noncomputable section
variable (A : Type) [AddCommGroup A] [Finite A]
variable {A}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (f : (A →+ QZ) →+ QZ) : ∃ a : A, ∀ χ : A →+ QZ, χ a = f χ := by
  let ev : A →+ ((A →+ QZ) →+ QZ) := AddMonoidHom.flip (AddMonoidHom.id (A →+ QZ))
  have hinj : Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra h
    obtain ⟨χ, hχ⟩ := exists_hom_QZ_ne_zero h
    exact hχ (DFunLike.congr_fun ha χ)
  have hbij : Bijective ev := hinj.bijective_of_nat_card_le (by rw [card_hom_QZ, card_hom_QZ])
  obtain ⟨a, ha⟩ := hbij.2 f
  exact ⟨a, fun χ => DFunLike.congr_fun ha χ⟩
end ReciprocityTheory.DiscreteGroups.LocalClassField
