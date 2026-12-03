-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.valueGroup_eq_zmultiples_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:43:50.787848+00:00
-- url     : https://prove2.me/submissions/e2f6f017-0794-4609-8605-dd635112c668

import Theorems.hex_b6.hex_87.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_one_mem_valueGroup
import Theorems.hex_29.hex_88.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_map_divHom_zmultiples
import Theorems.hex_ea.hex_f6.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_map_divHom_top
import Theorems.hex_65.hex_47.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_divHom_injective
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

theorem solution (he : 0 < eK p K) :
    valueGroup p K = AddSubgroup.zmultiples ((eK p K : ℝ)⁻¹) := by
  have heR : (eK p K : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  have hleft : AddSubgroup.zmultiples (1 : ℝ) ≤ valueGroup p K :=
    AddSubgroup.zmultiples_le.mpr (one_mem_valueGroup p K)
  have hright : valueGroup p K ≤ AddSubgroup.zmultiples ((eK p K : ℝ)⁻¹) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := AddSubgroup.mem_map.mp hy
    obtain ⟨n, hn⟩ := exists_int_eK_mul_vbar p K x hx
    apply AddSubgroup.mem_zmultiples_iff.mpr
    refine ⟨n, ?_⟩
    rw [zsmul_eq_mul]
    calc
      (n : ℝ) * (eK p K : ℝ)⁻¹ =
          ((eK p K : ℝ) * (eK p K : ℝ)⁻¹) * vbar p x := by rw [hn]; ring
      _ = vbar p x := by rw [mul_inv_cancel₀ heR, one_mul]
  have hidx : (AddSubgroup.zmultiples (1 : ℝ)).relIndex
      (AddSubgroup.zmultiples ((eK p K : ℝ)⁻¹)) = eK p K := by
    rw [← map_divHom_zmultiples he, ← map_divHom_top (eK p K),
      AddSubgroup.relIndex_map_map_of_injective _ _ (divHom_injective he),
      AddSubgroup.relIndex_top_right, Int.index_zmultiples]
    simp
  have hmul := AddSubgroup.relIndex_mul_relIndex
    (AddSubgroup.zmultiples (1 : ℝ)) (valueGroup p K)
    (AddSubgroup.zmultiples ((eK p K : ℝ)⁻¹)) hleft hright
  change eK p K * (valueGroup p K).relIndex
    (AddSubgroup.zmultiples ((eK p K : ℝ)⁻¹)) = _ at hmul
  rw [hidx] at hmul
  have hone : (valueGroup p K).relIndex
      (AddSubgroup.zmultiples ((eK p K : ℝ)⁻¹)) = 1 :=
    Nat.mul_left_cancel he (by simpa using hmul)
  exact le_antisymm hright (AddSubgroup.relIndex_eq_one.mp hone)
