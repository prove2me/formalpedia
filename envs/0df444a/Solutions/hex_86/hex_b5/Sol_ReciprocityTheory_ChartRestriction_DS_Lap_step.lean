-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:03:01.468261+00:00
-- url     : https://prove2.me/submissions/834b0eaa-2488-47ec-821e-f7e4eb2a267e

import Definitions.hex_5c.hex_69.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_StepDownStatement
import Definitions.hex_8d.hex_83.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_StepDown
import Definitions.hex_6a.hex_ce.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_StepUp
import Definitions.hex_1d.hex_0f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_ImportsAlt
import Theorems.hex_a4.hex_b6.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_stepDown
import Theorems.hex_95.hex_47.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_stepUp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
namespace ReciprocityTheory.ChartRestriction.DS.Lap
theorem _root_.solution : StepStatement := by
  intro hIS k r ε u h hg hp hq
  exact ⟨stepDown hIS k r ε u h hg hp hq, stepUp hIS k r ε u h hg hp hq⟩
end ReciprocityTheory.ChartRestriction.DS.Lap
