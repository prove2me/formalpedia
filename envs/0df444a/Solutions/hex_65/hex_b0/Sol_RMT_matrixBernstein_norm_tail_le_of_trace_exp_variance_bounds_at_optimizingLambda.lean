-- Prove2me | solution 1 for RMT.matrixBernstein_norm_tail_le_of_trace_exp_variance_bounds_at_optimizingLambda
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:08:59.254599+00:00
-- url     : https://prove2.me/submissions/a2ff8213-0a08-4326-b9df-9b3bcdb62e38

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_6c.hex_7c.Thm_RMT_matrixBernstein_norm_tail_le_of_one_sided_eigenvalue_tails_ae
import Theorems.hex_46.hex_3e.Thm_RMT_matrixBernsteinNormEventAESubsetUpperLower_of_summands_isHermitian_ae
import Theorems.hex_d3.hex_0d.Thm_RMT_matrixBernstein_upperTail_le_of_trace_exp_variance_bound_at_optimizingLambda
import Theorems.hex_19.hex_40.Thm_RMT_matrixBernstein_lowerTail_le_of_trace_exp_variance_bound_at_optimizingLambda

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72
namespace RMT
theorem _root_.solution
    {n N : ℕ} (hn : 0 < n)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K t : ℝ}
    (hσ : 0 < matrixBernsteinVarianceProxy μ X) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (h_square_integrable : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (htrace_int : Integrable
      (fun ω =>
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t •
              matrixBernsteinSum X ω))) μ)
    (htrace_int_neg : Integrable
      (fun ω =>
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t •
              matrixBernsteinSum (fun i ω => -X i ω) ω))) μ)
    (htrace_bound :
      matrixBernsteinTraceMgf μ X
          (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) ≤
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinMgfRate K
                (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) •
              matrixBernsteinVarianceMatrix μ X)))
    (htrace_bound_neg :
      matrixBernsteinTraceMgf μ (fun i ω => -X i ω)
          (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) ≤
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinMgfRate K
                (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) •
              matrixBernsteinVarianceMatrix μ (fun i ω => -X i ω)))) :
    (μ {ω | ‖matrixBernsteinSum X ω‖ ≥ t}).toReal ≤
      matrixBernsteinTailBound n (matrixBernsteinVarianceProxy μ X) K t := by
  exact matrixBernstein_norm_tail_le_of_one_sided_eigenvalue_tails_ae
    hn X μ ht
    (matrixBernsteinNormEventAESubsetUpperLower_of_summands_isHermitian_ae hn hX_symmetric)
    (matrixBernstein_upperTail_le_of_trace_exp_variance_bound_at_optimizingLambda
      hn X μ hσ hK ht h_square_integrable hX_symmetric htrace_int htrace_bound)
    (matrixBernstein_lowerTail_le_of_trace_exp_variance_bound_at_optimizingLambda
      hn X μ hσ hK ht h_square_integrable hX_symmetric htrace_int_neg htrace_bound_neg)
end RMT
