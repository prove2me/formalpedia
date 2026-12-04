-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.DivStartStatement_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:03:31.843137+00:00
-- url     : https://prove2.me/submissions/4cb3a162-6b57-4d67-affa-5aed5b0739aa

import Definitions.hex_d8.hex_a3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPf
import Definitions.hex_32.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPf
import Definitions.hex_ba.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasStatement
import Definitions.hex_57.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DivStartPf
import Definitions.hex_37.hex_5e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasPf
import Theorems.hex_9c.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetMeasStatement_holds
import Theorems.hex_d5.hex_2f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_DivSt_divStart_of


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
namespace ReciprocityTheory.ChartRestriction.G.AR.Up
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] :
    DivStartStatement (E := E) := DivSt.divStart_of FundSetMeasStatement_holds
end ReciprocityTheory.ChartRestriction.G.AR.Up
