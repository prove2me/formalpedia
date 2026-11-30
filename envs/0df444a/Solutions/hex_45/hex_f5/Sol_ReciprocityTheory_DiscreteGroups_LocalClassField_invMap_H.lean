-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.invMap_H
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:39:59.746947+00:00
-- url     : https://prove2.me/submissions/bf374281-b43e-4dbb-90f3-96160fc95753

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_cb.hex_4d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InflationH2InjectiveOfSameRamification
import Definitions.hex_01.hex_02.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InvRes
import Theorems.hex_ad.hex_8d.Thm_ReciprocityTheory_Coh_Cx_H_ind
import Theorems.hex_a7.hex_90.Thm_ReciprocityTheory_Coh_Cx_cls_congr
import Theorems.hex_9f.hex_ec.Thm_ReciprocityTheory_Coh_LongExactSequenceMaps_cls_congr
import Theorems.hex_01.hex_e2.Thm_ReciprocityTheory_Coh_ProjectiveLinePlaces_cls_congr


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
theorem _root_.solution {R : Type} [CommRing R] {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group G']
    [TopologicalSpace G'] [IsTopologicalGroup G'] {M : TRep R G} {M' : TRep R G'} (Q : Pair M M') (N : Subgroup G)
    [N.Normal] (N' : Subgroup G') [N'.Normal] (hN : ∀ g ∈ N', Q.φ g ∈ N) (n : ℕ) (x : (InflationRestrictionInvariants.invQ M N).H n) :
    Q.hom.H n ((InflationRestrictionInvariants.invP M N).hom.H n x) =
      (InflationRestrictionInvariants.invP M' N').hom.H n ((invMap Q N N' hN).hom.H n x) := by
  induction x using Cx.H_ind with
  | h x hx => exact Cx.cls_congr _ _ (Subtype.ext (funext fun _ => rfl))
end ReciprocityTheory.DiscreteGroups.LocalClassField
