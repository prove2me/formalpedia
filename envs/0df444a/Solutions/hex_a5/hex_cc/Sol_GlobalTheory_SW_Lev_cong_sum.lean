-- Prove2me | solution 1 for GlobalTheory.SW.Lev.cong_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:32:50.301784+00:00
-- url     : https://prove2.me/submissions/382a98f7-fe18-403c-90ca-8f654a7847a2

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_08.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsIntMulIntegral
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Theorems.hex_67.hex_ce.Thm_GlobalTheory_SW_Lev_cong_iff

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
namespace GlobalTheory.SW.Lev
theorem _root_.solution {𝔪 : Ideal (𝓞 E)} {u v : Fin r → Fin r → E} (h : ∀ i, Cong X 𝔪 (u i) (v i))
    (c : Fin r → 𝓞 E) : Cong X 𝔪 (∑ i, c i • u i) (∑ i, c i • v i) := by
  rw [cong_iff, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun i _ => smul_sub (c i) (u i) (v i) ▸ Submodule.smul_mem _ _ (cong_iff.1 (h i))
end GlobalTheory.SW.Lev
