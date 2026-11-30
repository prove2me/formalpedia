-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.I.bg_eLpNorm_two_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:40:54.886139+00:00
-- url     : https://prove2.me/submissions/4317fde4-2b57-4040-ab6e-5564c77b05e4

import Definitions.hex_32.hex_8f.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_HoloClosedNeed
import Definitions.hex_05.hex_52.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_ChartSymmEventuallyEq
import Definitions.hex_76.hex_66.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_Bergman
import Theorems.hex_dc.hex_08.Thm_ReciprocityTheory_L2DbarEstimates_I_bg_wint_eq_lintegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.I
open MeasureTheory Metric Filter Topology
open scoped ENNReal ContDiff NNReal
noncomputable section
variable {M : Type u} [TopologicalSpace M] [MeasurableSpace M]
namespace ReciprocityTheory.L2DbarEstimates.I
theorem _root_.solution (n : ℕ) (z : M → V n) (ps : M → ℝ) (hps : Measurable ps) (f : M → ℂ) :
    eLpNorm f 2 (bgMeas n z ps) = wint n z f ps ^ (1/(2:ℝ)) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num), bg_wint_eq_lintegral n z ps hps f,
    ENNReal.toReal_ofNat]
end ReciprocityTheory.L2DbarEstimates.I
