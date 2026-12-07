-- Prove2me | solution 2 for ReciprocityTheory.L2DbarEstimates.F.unwBack_norm_exp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:27.483621+00:00
-- url     : https://prove2.me/submissions/76830065-2add-4d58-abeb-baab14f682ba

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
