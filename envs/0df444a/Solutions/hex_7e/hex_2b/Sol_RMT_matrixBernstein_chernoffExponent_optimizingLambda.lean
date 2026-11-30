-- Prove2me | solution 1 for RMT.matrixBernstein_chernoffExponent_optimizingLambda
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:03:34.771211+00:00
-- url     : https://prove2.me/submissions/feea1bbd-b31e-4d19-9069-0e87ebfc8c94

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_94.hex_e0.Thm_RMT_matrixBernsteinOptimizingLambda_nonneg
import Theorems.hex_33.hex_73.Thm_RMT_matrixBernsteinMgfRate_den_optimizingLambda_eq
import Theorems.hex_f4.hex_c3.Thm_Matrix_matrixEntryContinuousLinearMap_apply
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_94.hex_cb.Thm_Matrix_traceRightMulLinearMap_apply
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
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution
    {σ_sq K t : ℝ} (hσ : 0 < σ_sq) (hK : 0 ≤ K) (ht : 0 ≤ t) :
    -(matrixBernsteinOptimizingLambda σ_sq K t * t) +
        matrixBernsteinMgfRate K (matrixBernsteinOptimizingLambda σ_sq K t) * σ_sq =
      -(t ^ 2 / 2) / (σ_sq + K * t / 3) := by
  let d : ℝ := σ_sq + K * t / 3
  have hd_pos : 0 < d := by
    exact add_pos_of_pos_of_nonneg hσ (div_nonneg (mul_nonneg hK ht) (by norm_num))
  have hl_nonneg : 0 ≤ matrixBernsteinOptimizingLambda σ_sq K t :=
    matrixBernsteinOptimizingLambda_nonneg hσ.le hK ht
  have hden_eq := matrixBernsteinMgfRate_den_optimizingLambda_eq
    (σ_sq := σ_sq) (K := K) (t := t) hσ hK ht
  have hden_ne : 1 - |matrixBernsteinOptimizingLambda σ_sq K t| * K / 3 ≠ 0 := by
    rw [hden_eq]
    exact div_ne_zero hσ.ne' hd_pos.ne'
  simp [matrixBernsteinMgfRate, matrixBernsteinOptimizingLambda]
  rw [abs_of_nonneg]
  rotate_left
  · exact div_nonneg ht hd_pos.le
  field_simp [hd_pos.ne', hden_ne]
  ring
end RMT
