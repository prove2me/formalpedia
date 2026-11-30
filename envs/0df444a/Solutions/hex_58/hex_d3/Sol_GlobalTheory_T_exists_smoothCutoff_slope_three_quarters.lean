-- Prove2me | solution 1 for GlobalTheory.T.exists_smoothCutoff_slope_three_quarters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:26:28.331537+00:00
-- url     : https://prove2.me/submissions/5f794dfa-1d6f-4435-afe2-cc4ca49652b9

import Mathlib
import Definitions.hex_3c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothCutoffSlopeThreeQuarters
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_64.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothCutoffSlopeThreeQuartersStatement
import Theorems.hex_20.hex_16.Thm_P2M_GlobalTheory_exists_isCut__d2db31b5a52b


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
theorem _root_.solution : ∀ T : ℝ, ∃ θ : ℝ → ℝ, IsCut T θ := by
  first | exact @GlobalTheory.exists_isCut₂ | exact GlobalTheory.exists_isCut₂ | (intros; apply GlobalTheory.exists_isCut₂ <;> assumption)
end _root_.GlobalTheory.T
