-- Prove2me | solution 1 for GlobalTheory.SW.Lev.red_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:40:12.848408+00:00
-- url     : https://prove2.me/submissions/6b706060-b72b-4aba-a6c2-462136d80581

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_08.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsIntMulIntegral
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Theorems.hex_c5.hex_0b.Thm_GlobalTheory_SW_Lev_cong_symm
import Theorems.hex_f8.hex_c9.Thm_GlobalTheory_SW_Lev_cong_trans
import Theorems.hex_40.hex_17.Thm_GlobalTheory_SW_Lev_coeff_cong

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
variable (D : Level X)
variable {D}
namespace GlobalTheory.SW.Lev
theorem _root_.solution {u : Fin r → Fin r → E} {k k' : GL (Fin r) (𝓞 E ⧸ D.𝔪)} (h : D.Red u k)
    (h' : D.Red u k') : k = k' := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨b, hb, h'⟩ := h'
  ext j i
  rw [← ha, ← hb]
  exact Ideal.Quotient.eq.2 (coeff_cong D (cong_trans (cong_symm (h i)) (h' i)) j)
end GlobalTheory.SW.Lev
