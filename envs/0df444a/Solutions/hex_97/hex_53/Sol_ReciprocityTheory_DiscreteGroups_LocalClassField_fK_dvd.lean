-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.fK_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:21:22.581134+00:00
-- url     : https://prove2.me/submissions/657a9f48-910b-432d-83a7-f526f525bc61

import Definitions.hex_1b.hex_8c.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsD
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_2d.hex_38.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsE
import Theorems.hex_aa.hex_65.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_finDim_of_le
import Theorems.hex_9d.hex_99.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_qK_eq_pow_fK
import Theorems.hex_85.hex_7a.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_qK_le_pow_finrank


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
variable (p : ℕ) [Fact p.Prime] {K L : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (hL : FiniteDimensional ℚ_[p] L) (h : K ≤ L) : fK p K ∣ fK p L := by
  have hK := finDim_of_le p hL h
  obtain ⟨f, -, hf, -⟩ := qK_le_pow_finrank p K hK hL h
  rw [qK_eq_pow_fK p L hL, qK_eq_pow_fK p K hK, ← pow_mul] at hf
  exact ⟨f, Nat.pow_right_injective (Fact.out : p.Prime).two_le hf⟩
end ReciprocityTheory.DiscreteGroups.LocalClassField
