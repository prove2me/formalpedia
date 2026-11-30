-- Prove2me | solution 1 for RMT.randomVectorLowerTailConstant_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:57:40.010058+00:00
-- url     : https://prove2.me/submissions/f2b063cd-564c-4d01-94ff-bb094a6f82a0

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution :
    0 < randomVectorLowerTailConstant := by
  unfold randomVectorLowerTailConstant hdpHansonWrightConstant
  positivity
end RMT
