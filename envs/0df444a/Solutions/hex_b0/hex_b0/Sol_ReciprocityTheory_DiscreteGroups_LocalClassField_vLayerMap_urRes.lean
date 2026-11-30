-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.vLayerMap_urRes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:51:32.264828+00:00
-- url     : https://prove2.me/submissions/44716be8-e91b-4ca6-b61a-36979cb380dd

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_cb.hex_4d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InflationH2InjectiveOfSameRamification
import Definitions.hex_01.hex_02.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InvRes
import Theorems.hex_2e.hex_8e.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_eK_Kur
import Theorems.hex_c9.hex_2d.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_eK_eq_mul
import Theorems.hex_44.hex_15.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_le_Kur
import Theorems.hex_9a.hex_2c.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_vLayerMap_spec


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
variable {p K L}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) (hL : FiniteDimensional ℚ_[p] L) (h : K ≤ L)
    (x : (urT p K).V) (y : (urT p L).V) (hxy : y.1 = x.1) :
    vLayerMap p L (MaximalUnramifiedExtension p L) y = (eLK p K L : ℤ) • vLayerMap p K (MaximalUnramifiedExtension p K) x := by
  apply Int.cast_injective (α := ℝ)
  rw [vLayerMap_spec p (le_Kur (K := L)), smul_eq_mul, Int.cast_mul, vLayerMap_spec p (le_Kur (K := K)), eK_Kur p hK,
    eK_Kur p hL, eK_eq_mul p hL h, hxy]
  push_cast
  ring
end ReciprocityTheory.DiscreteGroups.LocalClassField
