-- Prove2me | solution 1 for GlobalTheory.SW.Lev.relIndex_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:32:24.194898+00:00
-- url     : https://prove2.me/submissions/cc4b3476-61cb-4e45-88fe-fd1e12ccc19d

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_08.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsIntMulIntegral
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (omegaStd)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Lev
variable {O : Type} [CommRing O] {𝔞 𝔟 : Ideal O} {s t : O}
variable {M : Type} [AddCommGroup M] [Module O M]
namespace GlobalTheory.SW.Lev
theorem _root_.solution {A B C : AddSubgroup M} (h : C ≤ A) (h' : A ≤ C ⊔ B ⊓ A) :
    B.relIndex A = B.relIndex C := by
  have e : A = C ⊔ B ⊓ A := le_antisymm h' (sup_le h inf_le_right)
  rw [← AddSubgroup.inf_relIndex_right B A]
  conv_lhs => congr; rfl; rw [e]
  rw [AddSubgroup.relIndex_sup_right, ← AddSubgroup.inf_relIndex_right, inf_assoc,
    inf_eq_right.2 h, AddSubgroup.inf_relIndex_right]
end GlobalTheory.SW.Lev
