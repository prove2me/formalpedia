-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.AR.Up.poin_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T20:51:59.994281+00:00
-- url     : https://prove2.me/submissions/334b0737-600f-41ed-aa5b-ab7bb0f15616

import Definitions.hex_50.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfI
import Definitions.hex_2a.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPf
import Theorems.hex_ec.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_poin_of_inputs
import Theorems.hex_14.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_ff_holds
import Theorems.hex_ad.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_sumBall_holds
import Theorems.hex_16.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_lu_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up
open NumberField
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace ReciprocityTheory.ChartRestriction.G.AR.Up
theorem _root_.solution : PoinStatement (E := E) :=
  poin_of_inputs lu_holds PoinPf.sumBall_holds PoinPf.ff_holds
end ReciprocityTheory.ChartRestriction.G.AR.Up
