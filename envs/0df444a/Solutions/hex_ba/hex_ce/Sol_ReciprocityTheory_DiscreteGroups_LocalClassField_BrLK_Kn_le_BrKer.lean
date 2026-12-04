-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.BrLK_Kn_le_BrKer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:42:03.810903+00:00
-- url     : https://prove2.me/submissions/81be202a-0a02-4e1d-a0c5-25a5e339b593

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_cb.hex_4d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InflationH2InjectiveOfSameRamification
import Definitions.hex_51.hex_0a.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_BrBound
import Definitions.hex_01.hex_02.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InvRes
import Definitions.hex_9b.hex_76.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EqZeroOfMemBrKerOfCoprime
import Definitions.hex_a9.hex_b3.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_FinCoh
import Definitions.hex_ac.hex_53.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_Brauer
import Theorems.hex_90.hex_34.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_layerInf_Kur_mem_BrLK_Kn_iff
import Theorems.hex_b8.hex_c4.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_BrLK_mono
import Theorems.hex_46.hex_0b.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Kn_le_Kur
import Theorems.hex_b5.hex_a7.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_degLK_pos
import Theorems.hex_a4.hex_d3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_res_ur
import Theorems.hex_bd.hex_1d.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_invUr_bijective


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
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) (hL : FiniteDimensional ℚ_[p] L) (h : K ≤ L) :
    BrLK p K (Kn p K (degLK p K L)) ≤ BrKer h := by
  have hn : 0 < degLK p K L := degLK_pos hL
  intro x hx
  obtain ⟨z, rfl⟩ := BrLK_mono (Kn_le_Kur hn) hx
  have hz : degLK p K L • z = 0 := (layerInf_Kur_mem_BrLK_Kn_iff hK hn z).1 hx
  obtain ⟨y, hy, hinv⟩ := exists_res_ur hK hL h z
  rw [← map_nsmul, hz, map_zero] at hinv
  have hy0 : y = 0 := (invUr_bijective hL).1 (hinv.trans (map_zero _).symm)
  exact hy.trans (by rw [hy0, map_zero])
end ReciprocityTheory.DiscreteGroups.LocalClassField
