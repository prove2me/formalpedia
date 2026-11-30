-- Prove2me | solution 1 for RMT.matrixBernstein_norm_tail_le_of_lieb_recursions_and_individual_mgf_bounds_at_optimizingLambda
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:09:35.515328+00:00
-- url     : https://prove2.me/submissions/5f3f2bc5-facb-4199-aa28-13c85094f699

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_e3.hex_95.Thm_RMT_MatrixBernsteinIndependent_neg
import Theorems.hex_97.hex_13.Thm_RMT_matrixLargestEigenvalue_of_isHermitian
import Theorems.hex_4d.hex_fd.Thm_RMT_matrixBernsteinTraceMgf_le_of_lieb_recursion_and_individual_mgf_bounds
import Theorems.hex_65.hex_b0.Thm_RMT_matrixBernstein_norm_tail_le_of_trace_exp_variance_bounds_at_optimizingLambda
import Theorems.hex_f4.hex_c3.Thm_Matrix_matrixEntryContinuousLinearMap_apply
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_94.hex_cb.Thm_Matrix_traceRightMulLinearMap_apply
attribute [local simp] Matrix.matrixEntryContinuousLinearMap_apply
attribute [local simp] Matrix.singularValues_toEuclideanLin
attribute [local simp] Matrix.traceRightMulLinearMap_apply


attribute [local simp] RMT.matrixLargestEigenvalue_of_isHermitian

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
    (hindividual_pos :
      ∀ i,
        (matrixBernsteinIndividualMgf μ X
          (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) i).PosDef)
    (hindividual_pos_neg :
      ∀ i,
        (matrixBernsteinIndividualMgf μ (fun i ω => -X i ω)
          (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) i).PosDef)
    (hlieb_recursion :
      matrixBernsteinTraceMgf μ X
          (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) ≤
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinLogMgfSum μ X
              (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t))))
    (hlieb_recursion_neg :
      matrixBernsteinTraceMgf μ (fun i ω => -X i ω)
          (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) ≤
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinLogMgfSum μ (fun i ω => -X i ω)
              (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t))))
    (hindividual_mgf_bound :
      ∀ i,
        matrixBernsteinIndividualMgf μ X
            (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) i ≤
          NormedSpace.exp
            (matrixBernsteinMgfRate K
                (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) •
              ∫ ω, (X i ω) ^ 2 ∂μ))
    (hindividual_mgf_bound_neg :
      ∀ i,
        matrixBernsteinIndividualMgf μ (fun i ω => -X i ω)
            (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) i ≤
          NormedSpace.exp
            (matrixBernsteinMgfRate K
                (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) •
              ∫ ω, ((-X i ω) ^ 2) ∂μ)) :
    (μ {ω | ‖matrixBernsteinSum X ω‖ ≥ t}).toReal ≤
      matrixBernsteinTailBound n (matrixBernsteinVarianceProxy μ X) K t := by
  let l : ℝ := matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t
  let Xneg : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ := fun i ω => -X i ω
  have h_square_integrable_neg : ∀ i, Integrable (fun ω => (Xneg i ω) ^ 2) μ := by
    intro i
    simpa [Xneg, pow_two] using h_square_integrable i
  have hXneg_symmetric : ∀ i, ∀ᵐ ω ∂μ, (Xneg i ω).IsHermitian := by
    intro i
    exact (hX_symmetric i).mono fun _ hω => hω.neg
  have htrace_bound :
      matrixBernsteinTraceMgf μ X l ≤
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinMgfRate K l • matrixBernsteinVarianceMatrix μ X)) :=
    matrixBernsteinTraceMgf_le_of_lieb_recursion_and_individual_mgf_bounds
      μ X hindividual_pos h_square_integrable hX_symmetric
      (by simpa [l] using hlieb_recursion)
      (by simpa [l] using hindividual_mgf_bound)
  have htrace_bound_neg :
      matrixBernsteinTraceMgf μ Xneg l ≤
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinMgfRate K l • matrixBernsteinVarianceMatrix μ Xneg)) :=
    matrixBernsteinTraceMgf_le_of_lieb_recursion_and_individual_mgf_bounds
      μ Xneg
      (by simpa [Xneg, l] using hindividual_pos_neg)
      h_square_integrable_neg hXneg_symmetric
      (by simpa [Xneg, l] using hlieb_recursion_neg)
      (by simpa [Xneg, l] using hindividual_mgf_bound_neg)
  exact matrixBernstein_norm_tail_le_of_trace_exp_variance_bounds_at_optimizingLambda
    hn X μ hσ hK ht h_square_integrable hX_symmetric htrace_int htrace_int_neg
    (by simpa [l] using htrace_bound)
    (by simpa [Xneg, l] using htrace_bound_neg)
end RMT
