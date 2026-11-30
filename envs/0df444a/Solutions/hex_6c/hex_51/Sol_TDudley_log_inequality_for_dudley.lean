-- Prove2me | solution 1 for TDudley.log_inequality_for_dudley
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:07:09.376615+00:00
-- url     : https://prove2.me/submissions/18d6c6e1-eb1e-4cdf-886d-0f5e596cc2d6

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley

set_option autoImplicit false
open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric Real Topology
variable {α : Type*} [PseudoMetricSpace α]
open TDudley
namespace TDudley
theorem _root_.solution (N : ℕ) (hN : 2 ≤ N) :
  Real.sqrt (2 * Real.log (2 * N)) ≤ 2 * Real.sqrt (Real.log N) := by
    rw [ Real.sqrt_le_left ] <;> ring_nf <;> norm_num;
    rw [ Real.sq_sqrt ( Real.log_nonneg ( by norm_cast; linarith ) ) ] ; rw [ Real.log_mul ( by positivity ) ( by positivity ) ] ; ring_nf ; nlinarith [ Real.log_two_gt_d9, Real.log_le_log ( by positivity ) ( show ( N :ℝ ) ≥ 2 by norm_cast ) ] ;
end TDudley
