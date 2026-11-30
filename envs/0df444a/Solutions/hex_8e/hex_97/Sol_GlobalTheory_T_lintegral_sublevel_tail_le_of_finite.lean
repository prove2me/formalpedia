-- Prove2me | solution 1 for GlobalTheory.T.lintegral_sublevel_tail_le_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:56:47.096177+00:00
-- url     : https://prove2.me/submissions/ea9ed9cc-50f0-4676-b1a1-91a01fa6a930

import Mathlib
import Definitions.hex_ed.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralSublevelTailLeOfFinite
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_0a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralSublevelTailLeOfFiniteStatement
import Theorems.hex_c6.hex_0b.Thm_GlobalTheory_lintegral_sublevel_tail_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Y : Type) [MeasurableSpace Y] (μ : Measure Y) (g : Y → ℝ≥0∞) (x : Y → ℝ), Measurable x → ∫⁻ y, g y ∂μ < ⊤ → Measurable g → ∀ ε : ℝ≥0∞, 0 < ε → ∃ T0 : ℝ, ∀ T, T0 ≤ T → ∫⁻ y in {y | x y ≤ -T + 1}, g y ∂μ ≤ ε := by
  first | exact @GlobalTheory.lintegral_sublevel_tail_le | exact GlobalTheory.lintegral_sublevel_tail_le | (intros; apply GlobalTheory.lintegral_sublevel_tail_le <;> assumption)
end _root_.GlobalTheory.T
