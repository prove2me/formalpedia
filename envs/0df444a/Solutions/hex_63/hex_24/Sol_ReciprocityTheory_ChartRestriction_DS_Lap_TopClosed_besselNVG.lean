-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.TopClosed.besselNVG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:49:52.799883+00:00
-- url     : https://prove2.me/submissions/5c04c994-06d5-4d8f-b5e2-448bbd4f6472

import Definitions.hex_09.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_BesselVectors_BesselNVGOfNv
import Definitions.hex_d8.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_Imports
import Definitions.hex_f5.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_FamilyGapImplicationHolds
import Definitions.hex_41.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_NVHTop
import Definitions.hex_2a.hex_8f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_BesselVectors_Closed
import Theorems.hex_b6.hex_6f.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TopClosed_nvAll
import Theorems.hex_af.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TopFinal_besselNVG_of_nv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.TopClosed
namespace ReciprocityTheory.ChartRestriction.DS.Lap.TopClosed
theorem _root_.solution : TopNV.BesselNVG := TopFinal.besselNVG_of_nv nvAll
end ReciprocityTheory.ChartRestriction.DS.Lap.TopClosed
