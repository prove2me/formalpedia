-- Prove2me | solution 1 for GlobalTheory.ConcaveTwist.twShift_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:07:40.902127+00:00
-- url     : https://prove2.me/submissions/363c8701-8510-4ad9-86ab-1b4beaea8852

import Mathlib
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_74.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConcaveTwistEtaInequalities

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
open GlobalTheory GlobalTheory.ConcaveTwist
namespace GlobalTheory.ConcaveTwist
theorem _root_.solution (T : ℝ) (hT : 0 ≤ T) : twShift T ≤ 1 := by
  have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-T) by positivity)
  have h2 : Real.exp (-T) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  unfold twShift; linarith
end GlobalTheory.ConcaveTwist
