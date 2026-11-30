-- Prove2me | solution 1 for RMT.matrixBernsteinLogMgfSum_le_mgfRate_smul_varianceMatrix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:04:06.867616+00:00
-- url     : https://prove2.me/submissions/1be6b4d4-a7e9-4c4c-a07c-b02b2231d1a8

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_a7.hex_a0.Thm_RMT_matrixBernsteinVarianceSummand_integral_isHermitian
import Theorems.hex_97.hex_13.Thm_RMT_matrixLargestEigenvalue_of_isHermitian
import Theorems.hex_73.hex_23.Thm_Matrix_cfc_log_le_log_of_le_posDef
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
theorem _root_.solution {n N : ℕ}
    (μ : Measure Ω) (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) {K l : ℝ}
    (hindividual_pos : ∀ i, (matrixBernsteinIndividualMgf μ X l i).PosDef)
    (h_square_integrable : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (hindividual_mgf_bound :
      ∀ i,
        matrixBernsteinIndividualMgf μ X l i ≤
          NormedSpace.exp
            (matrixBernsteinMgfRate K l • ∫ ω, (X i ω) ^ 2 ∂μ)) :
    matrixBernsteinLogMgfSum μ X l ≤
      matrixBernsteinMgfRate K l • matrixBernsteinVarianceMatrix μ X := by
  classical
  have hterm :
      ∀ i,
        CFC.log (matrixBernsteinIndividualMgf μ X l i) ≤
          matrixBernsteinMgfRate K l • ∫ ω, (X i ω) ^ 2 ∂μ := by
    intro i
    have hVi : (∫ ω, (X i ω) ^ 2 ∂μ).IsHermitian :=
      matrixBernsteinVarianceSummand_integral_isHermitian i
        (h_square_integrable i) (hX_symmetric i)
    have hg_self : IsSelfAdjoint (matrixBernsteinMgfRate K l) := by
      rw [isSelfAdjoint_iff]
      simp
    have hlog_le :
        CFC.log (matrixBernsteinIndividualMgf μ X l i) ≤
          CFC.log
            (NormedSpace.exp
              (matrixBernsteinMgfRate K l • ∫ ω, (X i ω) ^ 2 ∂μ)) :=
      Matrix.cfc_log_le_log_of_le_posDef
        (X := matrixBernsteinIndividualMgf μ X l i)
        (Y := NormedSpace.exp
          (matrixBernsteinMgfRate K l • ∫ ω, (X i ω) ^ 2 ∂μ))
        (hindividual_pos i) (hindividual_mgf_bound i)
    have hlog_exp :
        CFC.log
            (NormedSpace.exp
              (matrixBernsteinMgfRate K l • ∫ ω, (X i ω) ^ 2 ∂μ)) =
          matrixBernsteinMgfRate K l • ∫ ω, (X i ω) ^ 2 ∂μ := by
      exact CFC.log_exp
        (matrixBernsteinMgfRate K l • ∫ ω, (X i ω) ^ 2 ∂μ)
        (ha := (show IsSelfAdjoint
          (matrixBernsteinMgfRate K l • ∫ ω, (X i ω) ^ 2 ∂μ) from
          hVi.smul hg_self))
    rwa [hlog_exp] at hlog_le
  have hsum :
      (∑ i : Fin N, CFC.log (matrixBernsteinIndividualMgf μ X l i)) ≤
        ∑ i : Fin N, matrixBernsteinMgfRate K l • ∫ ω, (X i ω) ^ 2 ∂μ :=
    Finset.sum_le_sum fun i _ => hterm i
  calc
    matrixBernsteinLogMgfSum μ X l =
        ∑ i : Fin N, CFC.log (matrixBernsteinIndividualMgf μ X l i) := by
          rfl
    _ ≤ ∑ i : Fin N, matrixBernsteinMgfRate K l • ∫ ω, (X i ω) ^ 2 ∂μ := hsum
    _ = matrixBernsteinMgfRate K l • matrixBernsteinVarianceMatrix μ X := by
          simp [matrixBernsteinVarianceMatrix, Finset.smul_sum]
end RMT
