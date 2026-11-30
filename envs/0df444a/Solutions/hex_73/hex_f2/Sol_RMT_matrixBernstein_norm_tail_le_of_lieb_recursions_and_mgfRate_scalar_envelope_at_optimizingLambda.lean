-- Prove2me | solution 1 for RMT.matrixBernstein_norm_tail_le_of_lieb_recursions_and_mgfRate_scalar_envelope_at_optimizingLambda
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:10:12.036971+00:00
-- url     : https://prove2.me/submissions/9a0b11a5-0d28-45b4-87ac-8d8194b0b63d

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_e3.hex_95.Thm_RMT_MatrixBernsteinIndependent_neg
import Theorems.hex_35.hex_c1.Thm_RMT_matrixBernsteinMgfRate_den_optimizingLambda_pos
import Theorems.hex_cf.hex_bf.Thm_RMT_matrixBernsteinIndividualMgf_posDef_of_ae_isHermitian
import Theorems.hex_0f.hex_11.Thm_RMT_matrixBernsteinIndividualMgf_bounds_of_mgfRate_scalar_envelope
import Theorems.hex_97.hex_13.Thm_RMT_matrixLargestEigenvalue_of_isHermitian
import Theorems.hex_66.hex_d4.Thm_RMT_matrixBernstein_norm_tail_le_of_lieb_recursions_and_individual_mgf_bounds_at_optimizingLambda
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
    (h_exp_int :
      ∀ i,
        Integrable
          (fun ω =>
            NormedSpace.exp
              (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t •
                X i ω)) μ)
    (h_exp_int_neg :
      ∀ i,
        Integrable
          (fun ω =>
            NormedSpace.exp
              (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t •
                (-X i ω))) μ)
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
    (hscalar :
      ∀ x : ℝ, |x| ≤ K →
        Real.exp (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t * x) ≤
          1 +
            matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t * x +
              matrixBernsteinMgfRate K
                (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) *
                x ^ 2) :
    (μ {ω | ‖matrixBernsteinSum X ω‖ ≥ t}).toReal ≤
      matrixBernsteinTailBound n (matrixBernsteinVarianceProxy μ X) K t := by
  let l : ℝ := matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t
  let Xneg : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ := fun i ω => -X i ω
  have hden : 0 ≤ 1 - |l| * K / 3 := by
    exact le_of_lt
      (matrixBernsteinMgfRate_den_optimizingLambda_pos
        (σ_sq := matrixBernsteinVarianceProxy μ X) hσ hK ht)
  have hXneg_symmetric : ∀ i, ∀ᵐ ω ∂μ, (Xneg i ω).IsHermitian := by
    intro i
    exact (hX_symmetric i).mono fun _ hω => hω.neg
  have h_integrable_neg : ∀ i, Integrable (Xneg i) μ := by
    intro i
    simpa [Xneg] using (h_integrable i).neg
  have h_square_integrable_neg : ∀ i, Integrable (fun ω => (Xneg i ω) ^ 2) μ := by
    intro i
    simpa [Xneg, pow_two] using h_square_integrable i
  have h_mean_zero_neg : ∀ i, ∫ ω, Xneg i ω ∂μ = 0 := by
    intro i
    simp only [Xneg]
    rw [integral_neg]
    simp [h_mean_zero i]
  have h_norm_bound_neg : ∀ i, ∀ᵐ ω ∂μ, ‖Xneg i ω‖ ≤ K := by
    intro i
    exact (h_norm_bound i).mono fun _ hω => by simpa [Xneg] using hω
  have hindividual_pos :
      ∀ i, (matrixBernsteinIndividualMgf μ X l i).PosDef := by
    intro i
    exact matrixBernsteinIndividualMgf_posDef_of_ae_isHermitian i
      (hX_symmetric i) (by simpa [l] using h_exp_int i)
  have hindividual_pos_neg :
      ∀ i, (matrixBernsteinIndividualMgf μ Xneg l i).PosDef := by
    intro i
    exact matrixBernsteinIndividualMgf_posDef_of_ae_isHermitian i
      (X := Xneg) (hXneg_symmetric i) (by simpa [Xneg, l] using h_exp_int_neg i)
  have hindividual_mgf_bound :
      ∀ i,
        matrixBernsteinIndividualMgf μ X l i ≤
          NormedSpace.exp
            (matrixBernsteinMgfRate K l • ∫ ω, (X i ω) ^ 2 ∂μ) := by
    exact matrixBernsteinIndividualMgf_bounds_of_mgfRate_scalar_envelope
      μ X hden hK
      (by intro i; simpa [l] using h_exp_int i)
      h_integrable h_square_integrable h_mean_zero hX_symmetric h_norm_bound
      (by simpa [l] using hscalar)
  have hindividual_mgf_bound_neg :
      ∀ i,
        matrixBernsteinIndividualMgf μ Xneg l i ≤
          NormedSpace.exp
            (matrixBernsteinMgfRate K l • ∫ ω, (Xneg i ω) ^ 2 ∂μ) := by
    exact matrixBernsteinIndividualMgf_bounds_of_mgfRate_scalar_envelope
      μ Xneg hden hK
      (by intro i; simpa [Xneg, l] using h_exp_int_neg i)
      h_integrable_neg h_square_integrable_neg h_mean_zero_neg hXneg_symmetric
      h_norm_bound_neg (by simpa [Xneg, l] using hscalar)
  exact matrixBernstein_norm_tail_le_of_lieb_recursions_and_individual_mgf_bounds_at_optimizingLambda
    hn X μ hσ hK ht h_square_integrable hX_symmetric htrace_int htrace_int_neg
    (by simpa [l] using hindividual_pos)
    (by simpa [Xneg, l] using hindividual_pos_neg)
    hlieb_recursion hlieb_recursion_neg
    (by simpa [l] using hindividual_mgf_bound)
    (by simpa [Xneg, l] using hindividual_mgf_bound_neg)
end RMT
