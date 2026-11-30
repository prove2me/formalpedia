-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.hasCompactSupport_arbB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:30:08.163992+00:00
-- url     : https://prove2.me/submissions/f7e67f38-0c5a-4c87-931f-3c159b9ee518

import Definitions.hex_eb.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigLamEquivData
import Definitions.hex_68.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigLamLeOfKTypes
import Definitions.hex_fe.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ArbitraryA
import Theorems.hex_cb.hex_d5.Thm_ReciprocityTheory_ChartRestriction_DS_norm_lt_of_arbB_ne
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
open scoped ContDiff
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
attribute [local instance] ReciprocityTheory.ChartRestriction.DS._p2m_local_instance_429215aeaf_15
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {r : ℝ} (hr : 0 < r) : HasCompactSupport (arbB (n := n) r) := by
  refine HasCompactSupport.intro (isCompact_closedBall (1 : Matrix (Fin n) (Fin n) ℂ) r) fun g hg => ?_
  by_contra h
  exact hg (by rw [Metric.mem_closedBall, dist_eq_norm]; exact (norm_lt_of_arbB_ne hr h).le)
end ReciprocityTheory.ChartRestriction.DS
