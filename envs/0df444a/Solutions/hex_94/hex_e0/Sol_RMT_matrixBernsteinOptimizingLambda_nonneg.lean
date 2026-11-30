-- Prove2me | solution 1 for RMT.matrixBernsteinOptimizingLambda_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:02:20.578204+00:00
-- url     : https://prove2.me/submissions/87ab04f8-305a-49bd-b7f7-793aed74cf24

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_5c.hex_26.Thm_RMT_matrixBernsteinOptimizingLambda_den_nonneg

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72
namespace RMT
theorem _root_.solution {σ_sq K t : ℝ}
    (hσ : 0 ≤ σ_sq) (hK : 0 ≤ K) (ht : 0 ≤ t) :
    0 ≤ matrixBernsteinOptimizingLambda σ_sq K t := by
  exact div_nonneg ht (matrixBernsteinOptimizingLambda_den_nonneg hσ hK ht)
end RMT
