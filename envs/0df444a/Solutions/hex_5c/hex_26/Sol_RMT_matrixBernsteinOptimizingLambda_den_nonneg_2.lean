-- Prove2me | solution 2 for RMT.matrixBernsteinOptimizingLambda_den_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:03:14.954814+00:00
-- url     : https://prove2.me/submissions/cd6b26c5-2864-4415-96cd-1fc5f2d50c63

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72
theorem solution {σ_sq K t : ℝ}
    (hσ : 0 ≤ σ_sq) (hK : 0 ≤ K) (ht : 0 ≤ t) :
    0 ≤ σ_sq + K * t / 3 := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
