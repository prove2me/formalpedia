-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.exists_res_ur
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:14:46.30149+00:00
-- url     : https://prove2.me/submissions/ce8da88e-e37b-4809-bb14-ea5ec3d9217f

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_cb.hex_4d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InflationH2InjectiveOfSameRamification
import Definitions.hex_01.hex_02.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InvRes
import Theorems.hex_75.hex_dd.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_urRes
import Theorems.hex_56.hex_5f.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_invUr_urRes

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
    (x : (urT p K).H 2) : ∃ y : (urT p L).H 2,
      (resPair h).hom.H 2 ((layerInf p K (MaximalUnramifiedExtension p K)).hom.H 2 x) = (layerInf p L (MaximalUnramifiedExtension p L)).hom.H 2 y ∧
      invUr p L y = degLK p K L • invUr p K x := by
  obtain ⟨P, hφ, hu, hP⟩ := exists_urRes hK hL h
  exact ⟨P.hom.H 2 x, hP 2 x, invUr_urRes hK hL h P hφ hu x⟩
end ReciprocityTheory.DiscreteGroups.LocalClassField
