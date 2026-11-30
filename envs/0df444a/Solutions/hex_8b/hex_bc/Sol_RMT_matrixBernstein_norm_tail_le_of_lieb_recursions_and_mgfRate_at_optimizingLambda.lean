-- Prove2me | solution 1 for RMT.matrixBernstein_norm_tail_le_of_lieb_recursions_and_mgfRate_at_optimizingLambda
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:10:49.209006+00:00
-- url     : https://prove2.me/submissions/6e483bff-809d-4a86-82fd-8cc5b765cbcd

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_e3.hex_95.Thm_RMT_MatrixBernsteinIndependent_neg
import Theorems.hex_dc.hex_81.Thm_RMT_matrixBernstein_scalar_mgfRate_envelope
import Theorems.hex_35.hex_c1.Thm_RMT_matrixBernsteinMgfRate_den_optimizingLambda_pos
import Theorems.hex_37.hex_3b.Thm_RMT_matrixBernsteinIndividual_exp_integrable_of_integrable_norm_bound
import Theorems.hex_97.hex_13.Thm_RMT_matrixLargestEigenvalue_of_isHermitian
import Theorems.hex_ee.hex_ae.Thm_RMT_matrixBernstein_trace_exp_integrable_of_summands_integrable_norm_bound_isHermitian_ae
import Theorems.hex_73.hex_f2.Thm_RMT_matrixBernstein_norm_tail_le_of_lieb_recursions_and_mgfRate_scalar_envelope_at_optimizingLambda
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
    (h_integrable : ∀ i, Integrable (X i) μ)
    (h_square_integrable : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (h_mean_zero : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_norm_bound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K)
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
              (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t)))) :
    (μ {ω | ‖matrixBernsteinSum X ω‖ ≥ t}).toReal ≤
      matrixBernsteinTailBound n (matrixBernsteinVarianceProxy μ X) K t := by
  let l : ℝ := matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t
  let Xneg : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ := fun i ω => -X i ω
  have htrace_int : Integrable
      (fun ω =>
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t •
              matrixBernsteinSum X ω))) μ := by
    exact
      matrixBernstein_trace_exp_integrable_of_summands_integrable_norm_bound_isHermitian_ae
        (X := X) (K := K)
        (l := matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t)
        h_integrable hX_symmetric h_norm_bound
  have h_integrable_neg : ∀ i, Integrable (Xneg i) μ := by
    intro i
    simpa [Xneg] using (h_integrable i).neg
  have hXneg_symmetric : ∀ i, ∀ᵐ ω ∂μ, (Xneg i ω).IsHermitian := by
    intro i
    exact (hX_symmetric i).mono fun _ hω => hω.neg
  have h_norm_bound_neg : ∀ i, ∀ᵐ ω ∂μ, ‖Xneg i ω‖ ≤ K := by
    intro i
    exact (h_norm_bound i).mono fun _ hω => by simpa [Xneg] using hω
  have h_exp_int :
      ∀ i,
        Integrable
          (fun ω =>
            NormedSpace.exp
              (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t •
                X i ω)) μ := by
    intro i
    exact matrixBernsteinIndividual_exp_integrable_of_integrable_norm_bound
      (X := X) (K := K)
      (l := matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t)
      i (h_integrable i) (h_norm_bound i)
  have h_exp_int_neg :
      ∀ i,
        Integrable
          (fun ω =>
            NormedSpace.exp
              (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t •
                (-X i ω))) μ := by
    intro i
    have htmp :
        Integrable
          (fun ω => NormedSpace.exp (l • Xneg i ω)) μ :=
      matrixBernsteinIndividual_exp_integrable_of_integrable_norm_bound
        (X := Xneg) (K := K) (l := l) i
        (h_integrable_neg i) (h_norm_bound_neg i)
    simpa [Xneg, l] using htmp
  have htrace_int_neg : Integrable
      (fun ω =>
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t •
              matrixBernsteinSum (fun i ω => -X i ω) ω))) μ := by
    have htmp :
        Integrable
          (fun ω => Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum Xneg ω))) μ :=
      matrixBernstein_trace_exp_integrable_of_summands_integrable_norm_bound_isHermitian_ae
        (X := Xneg) (K := K) (l := l)
        h_integrable_neg hXneg_symmetric h_norm_bound_neg
    simpa [Xneg, l] using htmp
  exact
    matrixBernstein_norm_tail_le_of_lieb_recursions_and_mgfRate_scalar_envelope_at_optimizingLambda
      hn X μ hσ hK ht h_integrable h_square_integrable h_mean_zero hX_symmetric
      h_norm_bound htrace_int htrace_int_neg h_exp_int h_exp_int_neg hlieb_recursion
      hlieb_recursion_neg
      (fun x hx =>
        matrixBernstein_scalar_mgfRate_envelope
          (K := K)
          (l := matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t)
          (matrixBernsteinMgfRate_den_optimizingLambda_pos
            (σ_sq := matrixBernsteinVarianceProxy μ X) hσ hK ht)
          hx)
end RMT
