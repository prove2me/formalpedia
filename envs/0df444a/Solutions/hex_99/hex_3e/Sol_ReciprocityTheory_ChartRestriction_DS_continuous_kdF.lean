-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.continuous_kdF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:32:24.166988+00:00
-- url     : https://prove2.me/submissions/e780b5c0-41e8-4d31-a3e6-40d0235b5438

import Definitions.hex_d3.hex_76.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_KDensA
import Definitions.hex_eb.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_KDensB
import Theorems.hex_27.hex_12.Thm_ReciprocityTheory_ChartRestriction_DS_kd_continuous_skMat
import Theorems.hex_b0.hex_6b.Thm_ReciprocityTheory_ChartRestriction_DS_kd_exp_continuous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
open Set Topology
variable {N : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution : Continuous (kdF N) := by
  exact kd_exp_continuous.comp kd_continuous_skMat
end ReciprocityTheory.ChartRestriction.DS
