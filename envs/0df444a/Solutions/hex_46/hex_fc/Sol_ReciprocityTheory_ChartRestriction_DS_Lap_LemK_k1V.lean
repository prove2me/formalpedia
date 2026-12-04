-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.k1V
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:31:04.402428+00:00
-- url     : https://prove2.me/submissions/678ff496-4801-45ef-876d-003e63e097ab

import Definitions.hex_58.hex_15.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_StandardKTypeOfCentralChar
import Definitions.hex_e4.hex_f9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_CentralChar
import Definitions.hex_a9.hex_c2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_K1V
import Theorems.hex_1f.hex_38.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_centralChar
import Theorems.hex_21.hex_c6.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_standardKType_of_centralChar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution (n : ℕ) : LowestKTypeEulerTensorStandard n :=
  standardKType_of_centralChar n (centralChar n)
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
