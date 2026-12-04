-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.localUnfoldB_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:39:54.30218+00:00
-- url     : https://prove2.me/submissions/7009c113-0c48-41de-863a-788a13e498a4

import Definitions.hex_9b.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldPfC
import Definitions.hex_db.hex_00.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldStatementPf
import Theorems.hex_47.hex_d3.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUB_localUnfoldB_of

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
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] (hLU : LUStatement (E := E)) :
    LocalUnfoldBStatement (E := E) := LUB.localUnfoldB_of hLU
end ReciprocityTheory.ChartRestriction.G.AR.Up
