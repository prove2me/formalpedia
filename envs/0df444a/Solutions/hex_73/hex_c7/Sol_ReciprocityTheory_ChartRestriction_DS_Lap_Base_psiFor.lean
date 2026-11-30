-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.Base.psiFor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:54:23.843181+00:00
-- url     : https://prove2.me/submissions/15da1558-fa10-47a3-9a82-8e94af39ef17

import Definitions.hex_5d.hex_ce.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_AssemblyStatement
import Definitions.hex_87.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiFor
import Definitions.hex_c2.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_PsiFor
import Theorems.hex_11.hex_d8.Thm_ReciprocityTheory_ChartRestriction_DS_S7_isPsiFor_psiM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Base
theorem _root_.solution : PsiForStatement :=
  fun _ ε lam h T μ hlam hμ hh hq h8 => S7.isPsiFor_psiM ε lam h T μ hlam hμ hh hq h8
end ReciprocityTheory.ChartRestriction.DS.Lap.Base
