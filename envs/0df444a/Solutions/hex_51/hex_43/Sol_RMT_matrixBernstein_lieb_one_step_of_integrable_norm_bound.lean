-- Prove2me | solution 1 for RMT.matrixBernstein_lieb_one_step_of_integrable_norm_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:03:43.686148+00:00
-- url     : https://prove2.me/submissions/2550e9b2-87e8-4111-9be9-01bfa916f9cf

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_37.hex_3b.Thm_RMT_matrixBernsteinIndividual_exp_integrable_of_integrable_norm_bound
import Theorems.hex_dc.hex_b0.Thm_RMT_matrixBernstein_lieb_trace_integrable_of_integrable_norm_bound
import Theorems.hex_f4.hex_c3.Thm_Matrix_matrixEntryContinuousLinearMap_apply
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_94.hex_cb.Thm_Matrix_traceRightMulLinearMap_apply
import Theorems.hex_7a.hex_5d.Thm_RMT_lieb_inequality_random_matrices_hdp_5_4_9
attribute [local simp] Matrix.matrixEntryContinuousLinearMap_apply
attribute [local simp] Matrix.singularValues_toEuclideanLin
attribute [local simp] Matrix.traceRightMulLinearMap_apply



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72
namespace RMT
theorem _root_.solution {n N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) {K l : ℝ}
    (H : Matrix (Fin n) (Fin n) ℝ) (i : Fin N)
    (hH : H.IsHermitian)
    (h_X_int : Integrable (X i) μ)
    (hX_symmetric : ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_norm_bound : ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K) :
    ∫ ω, Matrix.trace (NormedSpace.exp (H + l • X i ω)) ∂μ ≤
      Matrix.trace
        (NormedSpace.exp (H + CFC.log (matrixBernsteinIndividualMgf μ X l i))) := by
  have hl_self : IsSelfAdjoint l := by
    rw [isSelfAdjoint_iff]
    simp
  have hZ_symmetric : ∀ᵐ ω ∂μ, (l • X i ω).IsHermitian :=
    hX_symmetric.mono fun _ hω => hω.smul hl_self
  have h_trace_int :
      Integrable
        (fun ω => Matrix.trace (NormedSpace.exp (H + l • X i ω))) μ :=
    matrixBernstein_lieb_trace_integrable_of_integrable_norm_bound
      (X := X) (K := K) (l := l) H i h_X_int h_norm_bound
  have h_exp_int :
      Integrable (fun ω => NormedSpace.exp (l • X i ω)) μ :=
    matrixBernsteinIndividual_exp_integrable_of_integrable_norm_bound
      (X := X) (K := K) (l := l) i h_X_int h_norm_bound
  simpa [matrixBernsteinIndividualMgf] using
    lieb_inequality_random_matrices_hdp_5_4_9
      (μ := μ) (H := H) (Z := fun ω => l • X i ω)
      hH hZ_symmetric h_trace_int h_exp_int
end RMT
