-- Prove2me | solution 1 for RMT.hdpHansonWrightConstant_domain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:29:27.228499+00:00
-- url     : https://prove2.me/submissions/7d191480-4405-4570-8d27-556a435e5044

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
    4 * exp 1 ≤ hdpHansonWrightConstant := by
  unfold hdpHansonWrightConstant
  have hexp_ge_one : 1 ≤ exp 1 := one_le_exp (by norm_num : (0 : ℝ) ≤ 1)
  have hmul := mul_le_mul_of_nonneg_left hexp_ge_one
    (by positivity : 0 ≤ 4 * exp 1)
  nlinarith
end RMT
