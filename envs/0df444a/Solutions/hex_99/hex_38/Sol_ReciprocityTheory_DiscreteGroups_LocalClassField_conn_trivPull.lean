-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.conn_trivPull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:53:32.645451+00:00
-- url     : https://prove2.me/submissions/42aeba2d-fb5f-4f17-a006-5ed806bb2e68

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_cb.hex_4d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InflationH2InjectiveOfSameRamification
import Definitions.hex_01.hex_02.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InvRes
import Theorems.hex_6a.hex_12.Thm_ReciprocityTheory_Coh_admissibility_holds
import Theorems.hex_c5.hex_e6.Thm_ReciprocityTheory_Coh_connNat_holds
import Theorems.hex_b7.hex_49.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_admissible_int_rat_sequence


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
theorem _root_.solution {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group G']
    [TopologicalSpace G'] [IsTopologicalGroup G'] (φ : G' →* G) (hφ : Continuous φ) (δ δ')
    (hδ : Cx.IsConn (trivMap G (Int.castAddHom ℚ)).hom
      (trivMap G (QuotientAddGroup.mk' (Int.castAddHom ℚ).range)).hom δ)
    (hδ' : Cx.IsConn (trivMap G' (Int.castAddHom ℚ)).hom
      (trivMap G' (QuotientAddGroup.mk' (Int.castAddHom ℚ).range)).hom δ') (n : ℕ) (x) :
    δ' n ((trivPull φ hφ QZ).hom.H n x) = (trivPull φ hφ ℤ).hom.H (n + 1) (δ n x) :=
  connNat_holds ℤ _ _ _ _ _ _ _ _ _ _ (trivPull φ hφ ℤ).hom (trivPull φ hφ ℚ).hom (trivPull φ hφ QZ).hom δ δ'
    (admissibility_holds ℤ G _ _ _ _ _ (admissible_int_rat_sequence G)) (admissibility_holds ℤ G' _ _ _ _ _ (admissible_int_rat_sequence G'))
    (fun _ _ => rfl) (fun _ _ => rfl) hδ hδ' n x
end ReciprocityTheory.DiscreteGroups.LocalClassField
