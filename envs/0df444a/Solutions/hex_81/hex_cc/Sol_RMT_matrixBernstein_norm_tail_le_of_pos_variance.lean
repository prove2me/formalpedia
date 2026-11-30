-- Prove2me | solution 1 for RMT.matrixBernstein_norm_tail_le_of_pos_variance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:12:04.41802+00:00
-- url     : https://prove2.me/submissions/40b0ddf7-53f7-470f-9737-89d76e102882

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_e3.hex_95.Thm_RMT_MatrixBernsteinIndependent_neg
import Theorems.hex_a9.hex_4c.Thm_RMT_matrixBernstein_lieb_recursion_of_independent
import Theorems.hex_97.hex_13.Thm_RMT_matrixLargestEigenvalue_of_isHermitian
import Theorems.hex_ee.hex_ae.Thm_RMT_matrixBernstein_trace_exp_integrable_of_summands_integrable_norm_bound_isHermitian_ae
import Theorems.hex_54.hex_e6.Thm_RMT_matrixBernstein_norm_tail_le_of_lieb_recursions_and_mgfRate_at_optimizingLambda_nonempty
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
    {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K t : ℝ}
    (h_independent : MatrixBernsteinIndependent X μ)
    (hσ : 0 < matrixBernsteinVarianceProxy μ X) (ht : 0 ≤ t)
    (h_integrable : ∀ i, Integrable (X i) μ)
    (h_square_integrable : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (h_mean_zero : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_norm_bound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K) :
    (μ {ω | ‖matrixBernsteinSum X ω‖ ≥ t}).toReal ≤
      matrixBernsteinTailBound n (matrixBernsteinVarianceProxy μ X) K t := by
  let l : ℝ := matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t
  let Xneg : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ := fun i ω => -X i ω
  have h_independent_neg : MatrixBernsteinIndependent Xneg μ :=
    h_independent.neg
  have h_integrable_neg : ∀ i, Integrable (Xneg i) μ := by
    intro i
    simpa [Xneg] using (h_integrable i).neg
  have hXneg_symmetric : ∀ i, ∀ᵐ ω ∂μ, (Xneg i ω).IsHermitian := by
    intro i
    exact (hX_symmetric i).mono fun _ hω => hω.neg
  have h_norm_bound_neg : ∀ i, ∀ᵐ ω ∂μ, ‖Xneg i ω‖ ≤ K := by
    intro i
    exact (h_norm_bound i).mono fun _ hω => by simpa [Xneg] using hω
  have htrace_int :
      Integrable
        (fun ω => Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω))) μ :=
    matrixBernstein_trace_exp_integrable_of_summands_integrable_norm_bound_isHermitian_ae
      (X := X) (K := K) (l := l) h_integrable hX_symmetric h_norm_bound
  have htrace_int_neg :
      Integrable
        (fun ω => Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum Xneg ω))) μ :=
    matrixBernstein_trace_exp_integrable_of_summands_integrable_norm_bound_isHermitian_ae
      (X := Xneg) (K := K) (l := l)
      h_integrable_neg hXneg_symmetric h_norm_bound_neg
  have hlieb_recursion :
      matrixBernsteinTraceMgf μ X l ≤
        Matrix.trace (NormedSpace.exp (matrixBernsteinLogMgfSum μ X l)) :=
    matrixBernstein_lieb_recursion_of_independent
      μ X h_independent h_integrable hX_symmetric h_norm_bound htrace_int
  have hlieb_recursion_neg :
      matrixBernsteinTraceMgf μ Xneg l ≤
        Matrix.trace (NormedSpace.exp (matrixBernsteinLogMgfSum μ Xneg l)) :=
    matrixBernstein_lieb_recursion_of_independent
      μ Xneg h_independent_neg h_integrable_neg hXneg_symmetric h_norm_bound_neg
      htrace_int_neg
  exact
    matrixBernstein_norm_tail_le_of_lieb_recursions_and_mgfRate_at_optimizingLambda_nonempty
      hn hN X μ hσ ht h_integrable h_square_integrable h_mean_zero hX_symmetric
      h_norm_bound
      (by simpa [l] using hlieb_recursion)
      (by simpa [Xneg, l] using hlieb_recursion_neg)
end RMT
