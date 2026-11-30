-- Prove2me | solution 1 for RMT.matrixBernsteinTraceMgf_le_of_lieb_recursion_and_individual_mgf_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:04:43.445397+00:00
-- url     : https://prove2.me/submissions/f7545ed3-3b71-4ddd-9941-d7d5955079a3

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_1e.hex_7e.Thm_RMT_matrixBernsteinVarianceMatrix_isHermitian_ae
import Theorems.hex_97.hex_13.Thm_RMT_matrixLargestEigenvalue_of_isHermitian
import Theorems.hex_46.hex_ae.Thm_RMT_matrixBernsteinLogMgfSum_isHermitian
import Theorems.hex_8a.hex_4e.Thm_RMT_matrixBernsteinLogMgfSum_le_mgfRate_smul_varianceMatrix
import Theorems.hex_f4.hex_c3.Thm_Matrix_matrixEntryContinuousLinearMap_apply
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_94.hex_cb.Thm_Matrix_traceRightMulLinearMap_apply
import Theorems.hex_3e.hex_13.Thm_Matrix_trace_exp_monotone_of_le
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
theorem _root_.solution {n N : ℕ}
    (μ : Measure Ω) (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) {K l : ℝ}
    (hindividual_pos : ∀ i, (matrixBernsteinIndividualMgf μ X l i).PosDef)
    (h_square_integrable : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (hlieb_recursion :
      matrixBernsteinTraceMgf μ X l ≤
        Matrix.trace (NormedSpace.exp (matrixBernsteinLogMgfSum μ X l)))
    (hindividual_mgf_bound :
      ∀ i,
        matrixBernsteinIndividualMgf μ X l i ≤
          NormedSpace.exp
            (matrixBernsteinMgfRate K l • ∫ ω, (X i ω) ^ 2 ∂μ)) :
    matrixBernsteinTraceMgf μ X l ≤
      Matrix.trace
        (NormedSpace.exp (matrixBernsteinMgfRate K l • matrixBernsteinVarianceMatrix μ X)) := by
  have hlog_herm :
      (matrixBernsteinLogMgfSum μ X l).IsHermitian :=
    matrixBernsteinLogMgfSum_isHermitian μ X l hindividual_pos
  have hV : (matrixBernsteinVarianceMatrix μ X).IsHermitian :=
    matrixBernsteinVarianceMatrix_isHermitian_ae h_square_integrable hX_symmetric
  have hg_self : IsSelfAdjoint (matrixBernsteinMgfRate K l) := by
    rw [isSelfAdjoint_iff]
    simp
  have hlog_le :
      matrixBernsteinLogMgfSum μ X l ≤
        matrixBernsteinMgfRate K l • matrixBernsteinVarianceMatrix μ X :=
    matrixBernsteinLogMgfSum_le_mgfRate_smul_varianceMatrix μ X
      hindividual_pos h_square_integrable hX_symmetric hindividual_mgf_bound
  exact hlieb_recursion.trans
    (by
      simpa using
        Matrix.trace_exp_monotone_of_le hlog_herm (hV.smul hg_self) hlog_le)
end RMT
