-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.FD.unipotent_majorant_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T08:00:29.27335+00:00
-- url     : https://prove2.me/submissions/7172c260-ec5c-4c66-b8d5-6080bedc69d3

import Definitions.hex_79.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_UnipotentSubOneMajorantBound
import Definitions.hex_c5.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantBoundOrthogonalPart
import Theorems.hex_d2.hex_55.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_unipotent_majorant_bound_data

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open NumberField Complex
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace ReciprocityTheory.ChartRestriction.G.FD
theorem _root_.solution : ReducedFrameDomainCovering (E := E) := Data.unipotent_majorant_bound_data
end ReciprocityTheory.ChartRestriction.G.FD
