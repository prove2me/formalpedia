-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.card_h2_unramified_layer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:42:01.544454+00:00
-- url     : https://prove2.me/submissions/1b51fbd0-41aa-4b60-b7cd-e5ff30a3fdb3

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_c7.hex_ab.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_HSubsingletonOfUniquelyDivisible
import Definitions.hex_7e.hex_72.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnitsCT
import Definitions.hex_cd.hex_a9.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_BrUnrA
import Definitions.hex_cb.hex_4d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InflationH2InjectiveOfSameRamification
import Theorems.hex_5a.hex_4e.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_valuation_unramified_layer_h2_bijective
import Theorems.hex_7c.hex_7b.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_card_GalLK
import Theorems.hex_31.hex_b1.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_card_h2_trivial_int_cyclic
import Theorems.hex_4a.hex_75.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_degLK_Kn
import Theorems.hex_34.hex_a4.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_discreteTopology_GalLK
import Theorems.hex_04.hex_11.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_finiteDimensional_Kn
import Theorems.hex_fa.hex_c9.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_finite_GalLK
import Theorems.hex_e7.hex_c3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_mem_zpowers_frobLK_Kn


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
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) {n : ℕ} (hn : 0 < n) :
    Nat.card ((layer p K (Kn p K n)).H 2) = n := by
  have hL := finiteDimensional_Kn p K hK hn
  have := discreteTopology_GalLK (K := K) hL
  have := finite_GalLK (K := K) hL
  rw [Nat.card_congr (Equiv.ofBijective _ (valuation_unramified_layer_h2_bijective hK hn)),
    card_h2_trivial_int_cyclic _ (frobLK p K (Kn p K n)) (mem_zpowers_frobLK_Kn hK hn), card_GalLK, degLK_Kn hK hn]
end ReciprocityTheory.DiscreteGroups.LocalClassField
