-- Prove2me | solution 2 for GlobalTheory.SW.Lev.mem_mapL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:28:56.223356+00:00
-- url     : https://prove2.me/submissions/7eb0ed65-2817-44cb-a530-1109f77119b4

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_08.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsIntMulIntegral
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Theorems.hex_73.hex_b0.Thm_GlobalTheory_SW_Lev_lin_inv
import Theorems.hex_de.hex_2d.Thm_P2M_GlobalTheory_SW_Lev_lin_inv__7138958e0013
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
namespace GlobalTheory.SW.Lev
theorem _root_.solution {γ : GL (Fin r) E} {L : Lt E r} {v : Fin r → E} :
    v ∈ mapL γ L ↔ lin γ⁻¹ v ∈ L :=
  ⟨by rintro ⟨x, hx, rfl⟩; exact (lin_inv γ x).symm ▸ hx, fun h => ⟨_, h, lin_inv' γ v⟩⟩
end GlobalTheory.SW.Lev
