-- Prove2me | solution 2 for RMT.hdpHansonWrightConstant_offdiag_quad
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:14:04.10556+00:00
-- url     : https://prove2.me/submissions/5f95af59-39ef-4b75-b542-621f28f13819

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
theorem solution :
    64 * exp 1 ^ 2 ≤ hdpHansonWrightConstant := by
  try intros
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; first | omega | linarith | nlinarith | positivity | gcongr | norm_num)
  | grind
  | aesop
  | (try unfold exp; first | omega | linarith | nlinarith | positivity | gcongr | simp_all | grind)
