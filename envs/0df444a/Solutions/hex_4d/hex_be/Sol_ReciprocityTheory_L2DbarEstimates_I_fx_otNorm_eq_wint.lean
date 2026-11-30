-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.I.fx_otNorm_eq_wint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:35:10.498155+00:00
-- url     : https://prove2.me/submissions/753732a2-625f-48ac-81cf-8d91f5404658

import Definitions.hex_32.hex_8f.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_HoloClosedNeed
import Definitions.hex_83.hex_f9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_Imports
import Definitions.hex_2a.hex_47.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FixedA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.I
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal ContDiff
noncomputable section
namespace ReciprocityTheory.L2DbarEstimates.I
theorem _root_.solution {M : Type*} [MeasurableSpace M] (n : ℕ) (z : M → V n) (ph ph2 : M → ℝ)
    (j : ℕ) (F : M → ℂ) :
    otNorm n z ph ph2 j F = wint n z F (fun x => ph2 x + ((n : ℝ) + j) * ph x) := by
  unfold otNorm wint
  refine lintegral_congr fun x => ?_
  rw [show -ph2 x - ((n : ℝ) + j) * ph x = -(ph2 x + ((n : ℝ) + j) * ph x) by ring]
end ReciprocityTheory.L2DbarEstimates.I
