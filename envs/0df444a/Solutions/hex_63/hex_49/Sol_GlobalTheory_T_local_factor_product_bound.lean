-- Prove2me | solution 1 for GlobalTheory.T.local_factor_product_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:41:16.141069+00:00
-- url     : https://prove2.me/submissions/d7577eee-4634-48b6-bd47-e352dde057df

import Mathlib
import Definitions.hex_2c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorProductBound
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_7e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorProductBoundStatement
import Theorems.hex_19.hex_0f.Thm_GlobalTheory_EulerLocVol_tprod_locFactor_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
open scoped ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ), 2 ≤ r → Multipliable (locFactor E r) → 0 < ∏' v, locFactor E r v ∧ (∏' v, locFactor E r v)⁻¹ ≤ (∏ i ∈ Finset.Icc 2 r, ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ i) ^ fdeg E := by
  first | exact @GlobalTheory.EulerLocVol.tprod_locFactor_bound | exact GlobalTheory.EulerLocVol.tprod_locFactor_bound | (intros; apply GlobalTheory.EulerLocVol.tprod_locFactor_bound <;> assumption)
end _root_.GlobalTheory.T
