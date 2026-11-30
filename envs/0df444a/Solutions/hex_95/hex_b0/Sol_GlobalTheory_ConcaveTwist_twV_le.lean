-- Prove2me | solution 1 for GlobalTheory.ConcaveTwist.twV_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:19:51.545038+00:00
-- url     : https://prove2.me/submissions/d0a03c13-7c0e-479d-8b16-c562d6aeb08c

import Mathlib
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_74.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConcaveTwistEtaInequalities
import Theorems.hex_99.hex_68.Thm_GlobalTheory_ConcaveTwist_twShift_le_one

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
theorem _root_.solution (T y : ℝ) (hT : 0 ≤ T) : twV T y ≤ T + 1 := by
  have : y - T ≤ Real.log (1 + Real.exp (y - T)) := by
    calc y - T = Real.log (Real.exp (y - T)) := (Real.log_exp _).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) (by linarith)
  have := twShift_le_one T hT
  unfold twV; linarith
end GlobalTheory.ConcaveTwist
