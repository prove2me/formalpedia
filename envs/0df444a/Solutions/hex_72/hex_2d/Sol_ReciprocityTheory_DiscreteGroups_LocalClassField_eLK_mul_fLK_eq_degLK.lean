-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.eLK_mul_fLK_eq_degLK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:40:13.40336+00:00
-- url     : https://prove2.me/submissions/72820bf3-e074-43e9-8357-c90d242557ae

import Definitions.hex_1b.hex_8c.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsD
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_2d.hex_38.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsE
import Theorems.hex_ce.hex_cd.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_fK_eq_mul
import Theorems.hex_c9.hex_2d.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_eK_eq_mul
import Theorems.hex_a4.hex_33.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_eK_mul_fK
import Theorems.hex_cd.hex_42.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_eK_pos
import Theorems.hex_d6.hex_11.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_fK_pos
import Theorems.hex_aa.hex_65.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_finDim_of_le
import Theorems.hex_19.hex_34.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_finrank_eq_degLK_mul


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
theorem _root_.solution (hL : FiniteDimensional ℚ_[p] L) (h : K ≤ L) :
    eLK p K L * fLK p K L = degLK p K L := by
  have hK := finDim_of_le p hL h
  have h1 := finrank_eq_degLK_mul h hL
  rw [← eK_mul_fK p L hL, ← eK_mul_fK p K hK, eK_eq_mul p hL h, fK_eq_mul p hL h] at h1
  have h2 : (eLK p K L * fLK p K L) * (eK p K * fK p K) = degLK p K L * (eK p K * fK p K) := by
    rw [← h1]; ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (eK_pos p K hK) (fK_pos p K hK)) h2
end ReciprocityTheory.DiscreteGroups.LocalClassField
