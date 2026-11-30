-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.exists_urRes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:07:20.44563+00:00
-- url     : https://prove2.me/submissions/14d125e9-e45d-432e-bb11-410730abec50

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_cb.hex_4d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InflationH2InjectiveOfSameRamification
import Definitions.hex_01.hex_02.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InvRes
import Theorems.hex_0f.hex_fd.Thm_P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_invMap___f4a0dc30e620
import Theorems.hex_0a.hex_99.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_invMap_u
import Theorems.hex_45.hex_f5.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_invMap_H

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
    ∃ P : Pair (urT p K) (urT p L), (∀ σ : GK p L, P.φ (QuotientGroup.mk σ) = QuotientGroup.mk (resGK h σ)) ∧
      (∀ x, (P.u x).1 = x.1) ∧
      ∀ n x, (resPair h).hom.H n ((layerInf p K (MaximalUnramifiedExtension p K)).hom.H n x) =
        (layerInf p L (MaximalUnramifiedExtension p L)).hom.H n (P.hom.H n x) := by
  exact ⟨urRes hK hL h, invMap_φ (resPair h) _ _ _, invMap_u (resPair h) _ _ _, invMap_H (resPair h) _ _ _⟩
end ReciprocityTheory.DiscreteGroups.LocalClassField
