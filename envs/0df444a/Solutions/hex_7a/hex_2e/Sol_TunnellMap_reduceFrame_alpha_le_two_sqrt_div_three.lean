-- Prove2me | solution 1 for TunnellMap.reduceFrame_alpha_le_two_sqrt_div_three
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T17:24:54.563286+00:00
-- url     : https://prove2.me/submissions/6ad7c29d-dd5e-492d-9d7d-c79587c5b9b0

import Definitions.hex_be.hex_72.Def_TunnellMap_DeterministicFrame
import Definitions.hex_81.hex_3e.Def_TunnellMap_ReducedBasisBound
import Definitions.hex_5b.hex_0a.Def_TunnellMap_ResidualTargetTest
import Definitions.hex_f8.hex_1a.Def_TunnellMap_LagrangeGauss
import Theorems.hex_f5.hex_84.Thm_TunnellMap_isLagrangeGaussReduced_reduceFrame
import Theorems.hex_e5.hex_c5.Thm_TunnellMap_OrderedGenerator_reduced_alpha_le_two_sqrt_div_three


set_option autoImplicit true
open TunnellMap
open OrderedGenerator
variable {p : Triple}
namespace TunnellMap
theorem _root_.solution (F : OrthogonalFrame p) :
    (alpha (reduceFrame F) : ℝ) ≤ 2 * Real.sqrt ((dot p p : ℝ) / 3) :=
  reduced_alpha_le_two_sqrt_div_three _ (isLagrangeGaussReduced_reduceFrame F)
end TunnellMap
