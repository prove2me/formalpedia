-- Prove2me | solution 3 for ReciprocityTheory.L2DbarEstimates.F.unwBack_norm_exp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:48:05.069673+00:00
-- url     : https://prove2.me/submissions/e01a0783-eb03-4efb-93f8-d0d7903242ba

import Definitions.hex_4d.hex_e2.Def_ReciprocityTheory_L2DbarEstimates_Localization_UnweightBackStatement
import Definitions.hex_83.hex_f9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_Imports
import Definitions.hex_e7.hex_0b.Def_ReciprocityTheory_L2DbarEstimates_Localization_UnweightBackA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.F
open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace ComplexConjugate ContDiff
noncomputable section
theorem solution (a : ℝ) : ‖(Real.exp a : ℂ)‖ = Real.exp a := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Real.exp; first | rfl | ring | abel | norm_num | simp_all | grind)
