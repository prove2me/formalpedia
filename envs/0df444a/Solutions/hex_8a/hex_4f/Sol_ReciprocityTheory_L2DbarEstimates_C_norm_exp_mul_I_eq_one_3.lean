-- Prove2me | solution 3 for ReciprocityTheory.L2DbarEstimates.C.norm_exp_mul_I_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:45:21.632559+00:00
-- url     : https://prove2.me/submissions/d456bf4d-d352-4997-8402-08f08defa77d

import Definitions.hex_6e.hex_ee.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_Circle
import Definitions.hex_7f.hex_89.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_MeasurableEmbeddingRotAbout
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
theorem solution (θ : ℝ) : ‖Complex.exp ((θ : ℂ) * I)‖ = 1 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
