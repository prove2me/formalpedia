-- Prove2me | solution 1 for RMT.matrixBernstein_norm_tail_le_of_lieb_recursions_and_mgfRate_at_optimizingLambda_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:11:27.078174+00:00
-- url     : https://prove2.me/submissions/a7c7350f-b039-4d5b-a2c9-4e7a51bbb3c6

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_55.hex_ad.Thm_RMT_matrixBernstein_norm_bound_nonneg_of_index
import Theorems.hex_97.hex_13.Thm_RMT_matrixLargestEigenvalue_of_isHermitian
import Theorems.hex_8b.hex_bc.Thm_RMT_matrixBernstein_norm_tail_le_of_lieb_recursions_and_mgfRate_at_optimizingLambda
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
    (hσ : 0 < matrixBernsteinVarianceProxy μ X) (ht : 0 ≤ t)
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
  let i0 : Fin N := ⟨0, by simpa using hN⟩
  have hK : 0 ≤ K :=
    matrixBernstein_norm_bound_nonneg_of_index i0 (h_norm_bound i0)
  exact matrixBernstein_norm_tail_le_of_lieb_recursions_and_mgfRate_at_optimizingLambda
    hn X μ hσ hK ht h_integrable h_square_integrable h_mean_zero hX_symmetric
    h_norm_bound hlieb_recursion hlieb_recursion_neg
end RMT
