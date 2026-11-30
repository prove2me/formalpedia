-- Prove2me | solution 1 for Malliavin.IteratedIntegralFamily.IsBrownian.norm_sq_integral_two_boxKernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T12:00:06.125513+00:00
-- url     : https://prove2.me/submissions/43e7dc01-f9c4-409c-90a7-040a7b930e37

import Definitions.hex_cf.hex_aa.Def_Malliavin_CameronMartinTheorem
import Definitions.hex_c9.hex_8a.Def_Malliavin_IteratedIntegral
import Definitions.hex_ff.hex_5c.Def_Malliavin_WienerIntegral
import Theorems.hex_fd.hex_61.Thm_Malliavin_norm_sq_incrementProductLp
import Theorems.hex_80.hex_89.Thm_Malliavin_IteratedIntegralFamily_IsBrownian_integral_two_boxKernel

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace
universe u_1 u_2 u_3 u_4 u_5
open Malliavin
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
namespace Malliavin
namespace IteratedIntegralFamily.IsBrownian
theorem _root_.solution
    {J : IteratedIntegralFamily P} (hJ : J.IsBrownian B) (hB : IsPreBrownianReal B P)
    {a b c d : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    ‖J.integral 2 (boxKernel ![a, c] ![b, d])‖ ^ 2 = ((b : ℝ) - a) * ((d : ℝ) - c) := by
  rw [hJ.integral_two_boxKernel hB hab hbc hcd, norm_sq_incrementProductLp hB hab hbc hcd]
end IteratedIntegralFamily.IsBrownian
end Malliavin
