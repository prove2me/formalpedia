-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.valuation_unramified_closure_h2_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:04:02.370958+00:00
-- url     : https://prove2.me/submissions/fff97f85-8e04-4207-8852-c0f889ef11d9

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_c7.hex_ab.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_HSubsingletonOfUniquelyDivisible
import Definitions.hex_7e.hex_72.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnitsCT
import Definitions.hex_cd.hex_a9.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_BrUnrA
import Definitions.hex_cb.hex_4d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InflationH2InjectiveOfSameRamification
import Theorems.hex_5c.hex_a1.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_admissible_valuation_layer
import Theorems.hex_f4.hex_f6.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_eK_Kur_pos
import Theorems.hex_aa.hex_7e.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_bijective_H_of_adm
import Theorems.hex_84.hex_ef.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_layerU_Kur_H_subsingleton
import Theorems.hex_44.hex_15.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_le_Kur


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
    Bijective ((vLayer p K (MaximalUnramifiedExtension p K)).hom.H 2) :=
  bijective_H_of_adm (admissible_valuation_layer (eK_Kur_pos hK) le_Kur) 2
    (layerU_Kur_H_subsingleton hK 2 two_pos) (layerU_Kur_H_subsingleton hK 3 three_pos)
end ReciprocityTheory.DiscreteGroups.LocalClassField
