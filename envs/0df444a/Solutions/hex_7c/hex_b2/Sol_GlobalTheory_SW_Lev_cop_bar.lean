-- Prove2me | solution 1 for GlobalTheory.SW.Lev.cop_bar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:46:59.191123+00:00
-- url     : https://prove2.me/submissions/ac7ce63b-437b-4154-bbbb-c43f5f692be1

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_08.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsIntMulIntegral
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Theorems.hex_c6.hex_0f.Thm_GlobalTheory_SW_Lev_bar_bar
import Theorems.hex_a0.hex_97.Thm_GlobalTheory_SW_Lev_mem_conjI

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
theorem _root_.solution {P : Ideal (𝓞 E)} {s : 𝓞 E} (h : IsCoprime (Ideal.span {s}) P) :
    IsCoprime (Ideal.span {bar s}) (conjI P) := by
  obtain ⟨a, m, hm, e⟩ := cop_iff.1 h
  exact cop_iff.2 ⟨bar a, bar m, mem_conjI.2 (by rwa [bar_bar]),
    by rw [← map_mul, ← map_add, e, map_one]⟩
end GlobalTheory.SW.Lev
