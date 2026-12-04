-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.weyl_dimension_formula_product
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:07:50.778445+00:00
-- url     : https://prove2.me/submissions/0d1a2c2a-938b-4b1c-a2fe-3f1a393858e7

import Definitions.hex_63.hex_57.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_WeylForK
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_68.hex_e7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_WeylBridge
import Theorems.hex_88.hex_1f.Thm_weylForK_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
namespace ReciprocityTheory.ChartRestriction.DS.HW
theorem _root_.solution : WeylForKBody := by
  exact weylForK_closed
end ReciprocityTheory.ChartRestriction.DS.HW
