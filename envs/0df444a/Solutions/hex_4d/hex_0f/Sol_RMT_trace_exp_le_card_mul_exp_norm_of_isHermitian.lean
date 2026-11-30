-- Prove2me | solution 1 for RMT.trace_exp_le_card_mul_exp_norm_of_isHermitian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:04:29.341216+00:00
-- url     : https://prove2.me/submissions/065b4869-703b-4d6c-932d-744c4abb15e8

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_97.hex_13.Thm_RMT_matrixLargestEigenvalue_of_isHermitian
import Theorems.hex_e8.hex_18.Thm_RMT_eigenvaluesToEuclideanLin_le_norm
import Theorems.hex_f4.hex_c3.Thm_Matrix_matrixEntryContinuousLinearMap_apply
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_94.hex_cb.Thm_Matrix_traceRightMulLinearMap_apply
import Theorems.hex_08.hex_89.Thm_Matrix_trace_cfc_eq_spectralTrace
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
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    Matrix.trace (NormedSpace.exp A) ≤ (n : ℝ) * Real.exp ‖A‖ := by
  have htrace :
      Matrix.trace (NormedSpace.exp A) = Matrix.spectralTrace hA Real.exp := by
    rw [← CFC.real_exp_eq_normedSpace_exp (a := A)
      (ha := (show IsSelfAdjoint A from hA))]
    exact Matrix.trace_cfc_eq_spectralTrace hA Real.exp
  rw [htrace]
  unfold Matrix.spectralTrace
  calc
    (∑ i : Fin (Fintype.card (Fin n)), Real.exp (hA.eigenvaluesToEuclideanLin i))
        ≤ ∑ _i : Fin (Fintype.card (Fin n)), Real.exp ‖A‖ := by
          exact Finset.sum_le_sum fun i _ =>
            Real.exp_le_exp.mpr (eigenvaluesToEuclideanLin_le_norm hA i)
    _ = (n : ℝ) * Real.exp ‖A‖ := by
          simp
end RMT
