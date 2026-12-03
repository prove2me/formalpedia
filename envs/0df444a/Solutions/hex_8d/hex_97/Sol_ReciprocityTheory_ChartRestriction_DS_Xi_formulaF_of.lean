-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Xi.formulaF_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:11:11.417316+00:00
-- url     : https://prove2.me/submissions/263edaea-7a3f-4666-9767-d1ac365245ac

import Definitions.hex_1b.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_IndexEmbeddingBijective
import Definitions.hex_02.hex_1c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_FormulaFOf
import Theorems.hex_63.hex_d4.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_formulaF_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Xi
namespace ReciprocityTheory.ChartRestriction.DS.Xi
theorem _root_.solution (hB2 : InductiveHeisenbergInputs) : FormulaF := by
  exact FormulaFAux.formulaF_all
end ReciprocityTheory.ChartRestriction.DS.Xi
