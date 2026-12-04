-- Prove2me | solution 2 for ReciprocityTheory.DiscreteGroups.LocalClassField.exists_uniformiser_Kur
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:40:18.616326+00:00
-- url     : https://prove2.me/submissions/f66a2ad5-4168-42fd-b1d7-5d6f018d7ef8

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_c7.hex_ab.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_HSubsingletonOfUniquelyDivisible
import Definitions.hex_7e.hex_72.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnitsCT
import Definitions.hex_cd.hex_a9.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_BrUnrA
import Definitions.hex_cb.hex_4d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InflationH2InjectiveOfSameRamification
import Theorems.hex_44.hex_15.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_le_Kur
import Theorems.hex_6c.hex_d2.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_vOn_spec
import Theorems.hex_6c.hex_3e.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_vOn_surjective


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
variable {p K}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) :
    ∃ π : (urT p K).V, π.1 ∈ multOf p K ∧ (eK p K : ℝ) * vbar p π.1 = 1 := by
  obtain ⟨x, hx⟩ := vOn_surjective p K hK 1
  have h1 := vOn_spec p K x
  rw [hx, Int.cast_one] at h1
  have hx' : x.1 ∈ multOf p (MaximalUnramifiedExtension p K) := le_Kur (K := K) x.2
  exact ⟨toLayer p ⟨x.1, hx'⟩, x.2, h1.symm⟩
end ReciprocityTheory.DiscreteGroups.LocalClassField
