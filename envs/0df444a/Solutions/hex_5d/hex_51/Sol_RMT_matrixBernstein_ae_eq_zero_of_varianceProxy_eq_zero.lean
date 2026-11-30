-- Prove2me | solution 1 for RMT.matrixBernstein_ae_eq_zero_of_varianceProxy_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:04:51.352139+00:00
-- url     : https://prove2.me/submissions/2da19344-7de5-4976-b5d1-87c26606c0a0

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_97.hex_13.Thm_RMT_matrixLargestEigenvalue_of_isHermitian
import Theorems.hex_f4.hex_c3.Thm_Matrix_matrixEntryContinuousLinearMap_apply
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_83.hex_9c.Thm_Matrix_traceRightMulContinuousLinearMap_apply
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
    {n N : ℕ}
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h_square_integrable : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (hσ : matrixBernsteinVarianceProxy μ X = 0) :
    ∀ i, ∀ᵐ ω ∂μ, X i ω = 0 := by
  have hV_zero : matrixBernsteinVarianceMatrix μ X = 0 := by
    apply norm_eq_zero.mp
    simpa [matrixBernsteinVarianceProxy] using hσ
  have htrace_int :
      ∀ i, Integrable (fun ω => Matrix.trace ((X i ω) ^ 2)) μ := by
    intro i
    have hcomp :
        Integrable
          (fun ω =>
            Matrix.traceRightMulContinuousLinearMap
              (1 : Matrix (Fin n) (Fin n) ℝ) ((X i ω) ^ 2)) μ :=
      (Matrix.traceRightMulContinuousLinearMap
        (1 : Matrix (Fin n) (Fin n) ℝ)).integrable_comp (h_square_integrable i)
    simpa [Matrix.traceRightMulContinuousLinearMap_apply] using hcomp
  have htrace_integral :
      ∀ i,
        Matrix.trace (∫ ω, (X i ω) ^ 2 ∂μ) =
          ∫ ω, Matrix.trace ((X i ω) ^ 2) ∂μ := by
    intro i
    calc
      Matrix.trace (∫ ω, (X i ω) ^ 2 ∂μ) =
          Matrix.traceRightMulContinuousLinearMap
            (1 : Matrix (Fin n) (Fin n) ℝ) (∫ ω, (X i ω) ^ 2 ∂μ) := by
            simp [Matrix.traceRightMulContinuousLinearMap_apply]
      _ =
          ∫ ω,
            Matrix.traceRightMulContinuousLinearMap
              (1 : Matrix (Fin n) (Fin n) ℝ) ((X i ω) ^ 2) ∂μ := by
            exact (ContinuousLinearMap.integral_comp_comm
              (Matrix.traceRightMulContinuousLinearMap
                (1 : Matrix (Fin n) (Fin n) ℝ)) (h_square_integrable i)).symm
      _ = ∫ ω, Matrix.trace ((X i ω) ^ 2) ∂μ := by
            simp [Matrix.traceRightMulContinuousLinearMap_apply]
  have htrace_nonneg :
      ∀ i, 0 ≤ᵐ[μ] fun ω => Matrix.trace ((X i ω) ^ 2) := by
    intro i
    filter_upwards [hX_symmetric i] with ω hω
    have hsymm : (X i ω).IsSymm := by
      simpa using hω
    have hpsd : ((X i ω) ^ 2).PosSemidef := by
      simpa [pow_two, hsymm.eq] using Matrix.posSemidef_self_mul_conjTranspose (X i ω)
    exact hpsd.trace_nonneg
  have htraceV_sum :
      Matrix.trace (matrixBernsteinVarianceMatrix μ X) =
        ∑ i : Fin N, ∫ ω, Matrix.trace ((X i ω) ^ 2) ∂μ := by
    calc
      Matrix.trace (matrixBernsteinVarianceMatrix μ X) =
          ∑ i : Fin N, Matrix.trace (∫ ω, (X i ω) ^ 2 ∂μ) := by
            simp [matrixBernsteinVarianceMatrix]
      _ = ∑ i : Fin N, ∫ ω, Matrix.trace ((X i ω) ^ 2) ∂μ := by
            exact Finset.sum_congr rfl fun i _ => htrace_integral i
  have hscalar_sum_zero :
      (∑ i : Fin N, ∫ ω, Matrix.trace ((X i ω) ^ 2) ∂μ) = 0 := by
    rw [← htraceV_sum, hV_zero]
    simp
  have hscalar_integral_zero :
      ∀ i, ∫ ω, Matrix.trace ((X i ω) ^ 2) ∂μ = 0 := by
    intro i
    exact
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => integral_nonneg_of_ae (htrace_nonneg j))).1
        hscalar_sum_zero i (Finset.mem_univ i)
  intro i
  have htrace_ae_zero :
      (fun ω => Matrix.trace ((X i ω) ^ 2)) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (htrace_nonneg i) (htrace_int i)).1
      (hscalar_integral_zero i)
  filter_upwards [hX_symmetric i, htrace_ae_zero] with ω hω htr
  have hsymm : (X i ω).IsSymm := by
    simpa using hω
  have htr_mul :
      Matrix.trace ((X i ω) * (X i ω).conjTranspose) = 0 := by
    simpa [pow_two, hsymm.eq] using htr
  exact Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp htr_mul
end RMT
