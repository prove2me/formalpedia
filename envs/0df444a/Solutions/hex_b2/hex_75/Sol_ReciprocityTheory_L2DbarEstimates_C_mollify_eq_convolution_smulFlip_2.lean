-- Prove2me | solution 2 for ReciprocityTheory.L2DbarEstimates.C.mollify_eq_convolution_smulFlip
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:49:42.697293+00:00
-- url     : https://prove2.me/submissions/33a1e7cc-db37-409d-a367-9b4488714e22

import Definitions.hex_fd.hex_62.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_IntegralBumpProfOnePos
import Definitions.hex_80.hex_cc.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_RegConv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.C
open MeasureTheory Metric Set Filter Topology Complex
open scoped ENNReal
theorem solution (n : ℕ) (t : ℝ) (u : V n → ℂ) :
    mollify n t u = convolution u (moll n t) smulFlip volume := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
