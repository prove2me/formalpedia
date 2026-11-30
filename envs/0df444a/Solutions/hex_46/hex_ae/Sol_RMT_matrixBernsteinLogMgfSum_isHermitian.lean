-- Prove2me | solution 1 for RMT.matrixBernsteinLogMgfSum_isHermitian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:04:02.787137+00:00
-- url     : https://prove2.me/submissions/440fdc6c-e4fc-4c98-bdc5-595aec9af2b4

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
theorem _root_.solution {n N : ℕ} (μ : Measure Ω)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (l : ℝ)
    (hindividual_pos : ∀ i, (matrixBernsteinIndividualMgf μ X l i).PosDef) :
    (matrixBernsteinLogMgfSum μ X l).IsHermitian := by
  classical
  unfold matrixBernsteinLogMgfSum
  refine Finset.induction_on (Finset.univ : Finset (Fin N)) ?base ?step
  · simp
  · intro i s his hs
    rw [Finset.sum_insert his]
    have hM : IsSelfAdjoint (matrixBernsteinIndividualMgf μ X l i) :=
      (hindividual_pos i).isHermitian
    have hlog : (CFC.log (matrixBernsteinIndividualMgf μ X l i)).IsHermitian :=
      (show IsSelfAdjoint (CFC.log (matrixBernsteinIndividualMgf μ X l i)) from
        IsSelfAdjoint.log).isHermitian
    exact hlog.add hs
end RMT
