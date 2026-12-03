-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.vOn_surjective
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:51:47.616316+00:00
-- url     : https://prove2.me/submissions/17a85382-1236-4bbd-b6e5-58441f5c1ac1

import Theorems.hex_cd.hex_42.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_eK_pos
import Theorems.hex_8d.hex_30.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_valueGroup_eq_zmultiples_of_pos
import Theorems.hex_6c.hex_d2.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_vOn_spec
import Definitions.hex_a4.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsA
import Definitions.hex_a9.hex_2b.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsB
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

theorem solution (hK : FiniteDimensional ℚ_[p] K) : Function.Surjective (vOn p K) := by
  have he : 0 < eK p K := eK_pos p K hK
  intro z
  have heR : (eK p K : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  have hz : (z : ℝ) * (eK p K : ℝ)⁻¹ ∈ valueGroup p K := by
    rw [valueGroup_eq_zmultiples_of_pos p K he]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨z, by simp only [zsmul_eq_mul]⟩
  obtain ⟨x, hx, hxval⟩ := AddSubgroup.mem_map.mp hz
  refine ⟨⟨x, hx⟩, ?_⟩
  apply Int.cast_injective (α := ℝ)
  rw [vOn_spec, hxval, mul_left_comm, mul_inv_cancel₀ heR, mul_one]
