-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.FD.maxPointFrame_of_transference
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:00:30.564433+00:00
-- url     : https://prove2.me/submissions/91168a7e-1094-44ed-ae15-24edd49b5418

import Definitions.hex_79.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_NonvanishingNearHalfMax
import Definitions.hex_60.hex_a6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_NonvanishingNearHalfMaxHolds
import Definitions.hex_1b.hex_ba.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FrameAtMaximumOfTransference
import Definitions.hex_5c.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxPointFrameOfTransference
import Theorems.hex_23.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_FD_maxPointFrame_of_lower_bound
import Theorems.hex_4e.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_FD_latticeBoundAtMaximum_of_transference
import Theorems.hex_21.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_FD_orthonormalChartNormControl_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E]
namespace ReciprocityTheory.ChartRestriction.G.FD
theorem _root_.solution (hD5 : CoveringRadiusStatement) : FrameAtHalfMaximum (E := E) := maxPointFrame_of_lower_bound (latticeBoundAtMaximum_of_transference hD5) orthonormalChartNormControl_holds
end ReciprocityTheory.ChartRestriction.G.FD
