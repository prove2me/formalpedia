-- Prove2me | solution 1 for GlobalTheory.ConcaveTwist.twV_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:44:12.943517+00:00
-- url     : https://prove2.me/submissions/ade17b29-8712-4e81-b303-c1976d84fcdc

import Mathlib
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_74.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConcaveTwistEtaInequalities
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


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
theorem _root_.solution (T y : ℝ) (hy : 0 ≤ y) : 0 ≤ twV T y := by
  have he : Real.exp (y - T) = Real.exp y * Real.exp (-T) := by
    rw [← Real.exp_add]; ring_nf
  have h1 : 1 ≤ Real.exp y := Real.one_le_exp hy
  have : Real.log (1 + Real.exp (y - T)) ≤ y + twShift T := by
    have hr : y + twShift T = Real.log (Real.exp y * (1 + Real.exp (-T))) := by
      rw [Real.log_mul (Real.exp_pos y).ne' (by positivity), Real.log_exp]; rfl
    rw [hr]
    apply Real.log_le_log (by positivity)
    rw [he]; nlinarith [Real.exp_pos (-T)]
  unfold twV; linarith
end GlobalTheory.ConcaveTwist
