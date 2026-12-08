-- Prove2me | solution 3 for RMT.matrixBernsteinOptimizingLambda_den_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:05:19.689733+00:00
-- url     : https://prove2.me/submissions/fa34ff88-3845-4b60-9a03-e5b44222251f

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
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
