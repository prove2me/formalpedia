-- Prove2me | solution 1 for RMT.matrixBernsteinSum_norm_le_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:04:36.098244+00:00
-- url     : https://prove2.me/submissions/fcb763c3-84d9-40fe-ab37-150c05347817

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_97.hex_13.Thm_RMT_matrixLargestEigenvalue_of_isHermitian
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
theorem _root_.solution {n N : ℕ} {μ : Measure Ω}
    {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {K : ℝ}
    (h_norm_bound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K) :
    ∀ᵐ ω ∂μ, ‖matrixBernsteinSum X ω‖ ≤ (N : ℝ) * K := by
  classical
  have h_all : ∀ᵐ ω ∂μ, ∀ i, ‖X i ω‖ ≤ K :=
    Filter.eventually_all.mpr h_norm_bound
  filter_upwards [h_all] with ω hω
  calc
    ‖matrixBernsteinSum X ω‖ = ‖∑ i : Fin N, X i ω‖ := rfl
    _ ≤ ∑ i : Fin N, ‖X i ω‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, K := Finset.sum_le_sum fun i _ => hω i
    _ = (N : ℝ) * K := by
      simp [Finset.sum_const, nsmul_eq_mul]
end RMT
