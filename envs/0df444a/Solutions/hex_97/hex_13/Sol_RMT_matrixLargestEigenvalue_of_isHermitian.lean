-- Prove2me | solution 1 for RMT.matrixLargestEigenvalue_of_isHermitian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:36:46.048754+00:00
-- url     : https://prove2.me/submissions/d1b97ec3-3e7a-4bc1-9021-a7880f418ede

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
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
namespace RMT
theorem _root_.solution {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    matrixLargestEigenvalue hn A =
      hA.eigenvaluesToEuclideanLin ⟨0, by simpa using hn⟩ := by
  unfold matrixLargestEigenvalue
  rw [dif_pos hA]
end RMT
