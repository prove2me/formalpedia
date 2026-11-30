-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.FD.frameAtMaximum_of_transference
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:00:29.839232+00:00
-- url     : https://prove2.me/submissions/921abde3-acf9-48e4-b3b1-f21cffc27df6

import Definitions.hex_b6.hex_a8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LatticeBoundAtMaximumOfTransference
import Definitions.hex_80.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlagSpanBounds
import Definitions.hex_12.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthonormalChartNormControlHolds
import Definitions.hex_1b.hex_ba.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FrameAtMaximumOfTransference
import Theorems.hex_52.hex_26.Thm_ReciprocityTheory_ChartRestriction_G_FD_frameAtMaximum_of_lower_bound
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
theorem _root_.solution (hD5 : CoveringRadiusStatement) : FrameAtMaximum (E := E) :=
  frameAtMaximum_of_lower_bound (latticeBoundAtMaximum_of_transference hD5) orthonormalChartNormControl_holds
end ReciprocityTheory.ChartRestriction.G.FD
