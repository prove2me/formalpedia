-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.invBr_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:17:48.110646+00:00
-- url     : https://prove2.me/submissions/54e706f3-b2c6-4de8-adfa-377465519559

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
import Theorems.hex_da.hex_eb.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_inflation_unramified_closure_h2_bijective
import Theorems.hex_d4.hex_76.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_invBr_layerInf
import Theorems.hex_a4.hex_d3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_res_ur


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
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) (hL : FiniteDimensional ℚ_[p] L) (h : K ≤ L) (x : Br p K) :
    invBr p L ((resPair h).hom.H 2 x) = degLK p K L • invBr p K x := by
  obtain ⟨z, rfl⟩ := (inflation_unramified_closure_h2_bijective hK).2 x
  obtain ⟨y, hy, hinv⟩ := exists_res_ur hK hL h z
  rw [hy, invBr_layerInf hL, invBr_layerInf hK, hinv]
end ReciprocityTheory.DiscreteGroups.LocalClassField
