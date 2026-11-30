-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.exists_element_evaluating_characters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T21:02:14.845902+00:00
-- url     : https://prove2.me/submissions/58969446-33cc-481b-a810-889115ea07ef

import Mathlib
import Definitions.hex_5f.hex_8a.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_QZDefs
import Definitions.hex_96.hex_81.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecAbA
import Theorems.hex_90.hex_5e.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_eval_QZ
import Theorems.hex_82.hex_ca.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_pullChar_eq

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
variable {G : Type} [Group G] [TopologicalSpace G] {A : Type} [AddCommGroup A] (π : Additive G →+ A)
  (hc : IsLocallyConstant fun g : G => π (Additive.ofMul g))
variable {π}
include hc
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution [Finite A] (hπ : Surjective π) (f : charGrp G →+ QZ) :
    ∃ g : G, ∀ χ : charGrp G, (∀ g : G, π (Additive.ofMul g) = 0 → χ.1 (Additive.ofMul g) = 0) →
      χ.1 (Additive.ofMul g) = f χ := by
  obtain ⟨a, ha⟩ := exists_eval_QZ (f.comp (pullChar π hc))
  obtain ⟨g, rfl⟩ := hπ a
  refine ⟨Additive.toMul g, fun χ hχ => ?_⟩
  obtain ⟨ψ, rfl⟩ := exists_pullChar_eq hc hπ χ hχ
  exact ha ψ
end ReciprocityTheory.DiscreteGroups.LocalClassField
