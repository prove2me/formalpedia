-- Prove2me | solution 2 for ReciprocityTheory.DiscreteGroups.LocalClassField.vOn_surjective_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:35:37.79316+00:00
-- url     : https://prove2.me/submissions/1b58f227-44de-477f-a8b7-20dfc8347940

import Definitions.hex_a4.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsA
import Definitions.hex_a9.hex_2b.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsB
import Theorems.hex_8d.hex_30.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_valueGroup_eq_zmultiples_of_pos
import Theorems.hex_6c.hex_d2.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_vOn_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh
noncomputable section
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (he : 0 < eK p K) : Function.Surjective (vOn p K) := by
  have he' : (eK p K : ℝ) ≠ 0 := by positivity
  have h1 : ((eK p K : ℝ)⁻¹) ∈ valueGroup p K := by
    rw [valueGroup_eq_zmultiples_of_pos p K he]; exact AddSubgroup.mem_zmultiples _
  obtain ⟨x, hx, hxv⟩ := h1
  have h2 : vOn p K ⟨x, hx⟩ = 1 := by
    apply Int.cast_injective (α := ℝ)
    rw [vOn_spec, hxv, Int.cast_one, mul_inv_cancel₀ he']
  intro n
  exact ⟨n • ⟨x, hx⟩, by rw [map_zsmul, h2, smul_eq_mul, mul_one]⟩
end ReciprocityTheory.DiscreteGroups.LocalClassField
