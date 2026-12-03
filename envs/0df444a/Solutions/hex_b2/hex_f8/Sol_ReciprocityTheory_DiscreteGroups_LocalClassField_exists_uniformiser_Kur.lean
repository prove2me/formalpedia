-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.exists_uniformiser_Kur
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:01:18.709409+00:00
-- url     : https://prove2.me/submissions/56a2d767-800c-4a9c-9d88-8a778d19aa12

import Theorems.hex_6c.hex_3e.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_vOn_surjective
import Theorems.hex_85.hex_e4.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_multOf_mono
import Theorems.hex_44.hex_15.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_le_Kur
import Theorems.hex_62.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_toLayer_val
import Theorems.hex_6c.hex_d2.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_vOn_spec
import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_c7.hex_ab.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_HSubsingletonOfUniquelyDivisible
import Definitions.hex_7e.hex_72.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnitsCT
import Definitions.hex_cd.hex_a9.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_BrUnrA
import Definitions.hex_cb.hex_4d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InflationH2InjectiveOfSameRamification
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

theorem solution (hK : FiniteDimensional ℚ_[p] K) :
    ∃ π : (urT p K).V, π.1 ∈ multOf p K ∧ (eK p K : ℝ) * vbar p π.1 = 1 := by
  obtain ⟨x, hx⟩ := vOn_surjective p K hK 1
  let y : multOf p (MaximalUnramifiedExtension p K) :=
    ⟨x.1, multOf_mono p (le_Kur (p := p) (K := K)) x.2⟩
  refine ⟨toLayer p (K := K) y, ?_, ?_⟩
  · rw [toLayer_val]
    change x.1 ∈ multOf p K
    exact x.2
  · rw [toLayer_val]
    change (eK p K : ℝ) * vbar p x.1 = 1
    rw [← vOn_spec p K x, hx, Int.cast_one]
