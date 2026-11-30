-- Prove2me | solution 1 for GlobalTheory.SW.Lev.nakayama
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:38:38.978305+00:00
-- url     : https://prove2.me/submissions/66fa03d1-0f3d-4657-969d-48b2570270ca

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_08.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsIntMulIntegral
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Theorems.hex_37.hex_12.Thm_GlobalTheory_SW_Lev_cop_of_sub_one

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
theorem _root_.solution {L N : Submodule O M} (hL : L.FG) (h : L ≤ N ⊔ 𝔞 • L) :
    ∃ s, IsCoprime (Ideal.span {s}) 𝔞 ∧ ∀ v ∈ L, s • v ∈ N := by
  obtain ⟨s, hs, hle⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := 𝔞) (N := N) (N' := L) (P := L) hL le_rfl h
  exact ⟨s, cop_of_sub_one hs, fun v hv => hle (Submodule.smul_mem_pointwise_smul v s L hv)⟩
end GlobalTheory.SW.Lev
