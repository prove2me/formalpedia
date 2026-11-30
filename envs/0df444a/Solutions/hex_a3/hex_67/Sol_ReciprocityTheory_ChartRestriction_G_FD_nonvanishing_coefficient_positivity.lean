-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.FD.nonvanishing_coefficient_positivity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T15:29:41.794272+00:00
-- url     : https://prove2.me/submissions/846d1139-2dcc-4266-959f-621450b67e8e

import Definitions.hex_e1.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicOutsideLine
import Definitions.hex_50.hex_db.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CoefficientPositivity
import Definitions.hex_aa.hex_04.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_UnipotentLatticeLift
import Definitions.hex_6a.hex_40.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientsOfVectorGroup
import Definitions.hex_91.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_NonvanishingCoefficientPositivity
import Theorems.hex_5b.hex_50.Thm_ReciprocityTheory_ChartRestriction_G_FD_CoefficientPositivity_nonvanishing_coefficient_positivity_of
import Theorems.hex_dc.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_FD_fourier_coefficients_holds
import Theorems.hex_fa.hex_83.Thm_ReciprocityTheory_ChartRestriction_G_FD_unipotent_lattice_lift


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
theorem _root_.solution : NonvanishingCoefficientPositivity (E := E) := CoefficientPositivity.nonvanishing_coefficient_positivity_of unipotent_lattice_lift fourier_coefficients_holds
end ReciprocityTheory.ChartRestriction.G.FD
