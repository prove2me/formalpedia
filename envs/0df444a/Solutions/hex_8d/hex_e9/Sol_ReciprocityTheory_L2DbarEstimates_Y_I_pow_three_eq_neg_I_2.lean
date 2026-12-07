-- Prove2me | solution 2 for ReciprocityTheory.L2DbarEstimates.Y.I_pow_three_eq_neg_I
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:15.357894+00:00
-- url     : https://prove2.me/submissions/dbce82a2-b259-48a3-9916-70b8f59bdea2

import Definitions.hex_c1.hex_a3.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_EventuallyDifferentiableAtOfContDiffAt
import Definitions.hex_1f.hex_02.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_HoloSmooth
import Definitions.hex_b9.hex_1b.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FlatLocA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex ComplexConjugate Filter Topology
open scoped ContDiff
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y
noncomputable section
variable {n : ℕ}
theorem solution : I ^ 3 = -I := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
