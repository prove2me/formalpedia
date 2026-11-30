-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.llT_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:48:06.463886+00:00
-- url     : https://prove2.me/submissions/939fd75d-c5b7-4208-b879-e206db1c9669

import Definitions.hex_fc.hex_39.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineSecondChartSymmOfNe
import Definitions.hex_17.hex_85.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjLineChartTarget
import Theorems.hex_cc.hex_a2.Thm_ReciprocityTheory_AnForm_P_llT_smooth_chart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution (t : ℝ) (ht : 0 < t) (ht0 : t ≤ T0) : p1.Smooth (llT t) :=
  fun j => llT_smooth_chart t ht ht0 j
end ReciprocityTheory.AnForm.P
