-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Out.proved_UnramExtSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:51:42.252474+00:00
-- url     : https://prove2.me/submissions/528d286e-c0a5-46bf-a13f-edc9802e5a90

import Definitions.hex_7c.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_WeightedChartPullback_WeightIndep
import Definitions.hex_35.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_UnramExt
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Theorems.hex_b6.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Unr_unramExt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out
open Semi
namespace ReciprocityTheory.ChartRestriction.G.Out
theorem _root_.solution : UnramExtSt := ReciprocityTheory.ChartRestriction.G.Semi.Unr.unramExt
end ReciprocityTheory.ChartRestriction.G.Out
