-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.FD.coefficientConvolution_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T06:38:45.202477+00:00
-- url     : https://prove2.me/submissions/f08e000b-cde7-4068-884b-5223e2fe17eb

import Definitions.hex_46.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CoefficientConvolutionOfSubCoefficients
import Definitions.hex_ba.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SublatticeCoefficients
import Definitions.hex_52.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CoefficientConvolutionHolds
import Theorems.hex_d8.hex_20.Thm_ReciprocityTheory_ChartRestriction_G_FD_PeriodLatticeMembership_coefficientConvolution_of_subCoefficients
import Theorems.hex_0d.hex_ca.Thm_ReciprocityTheory_ChartRestriction_G_FD_SublatticeCoefficients_subCoeff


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
theorem _root_.solution : CoefficientConvolution (E := E) :=
  PeriodLatticeMembership.coefficientConvolution_of_subCoefficients (fun r X la P hP ξ hξ x hx ω hωp hωi k ν hk =>
    SublatticeCoefficients.subCoeff X la P hP ξ hξ x hx ω hωp hωi k ν hk)
end ReciprocityTheory.ChartRestriction.G.FD
