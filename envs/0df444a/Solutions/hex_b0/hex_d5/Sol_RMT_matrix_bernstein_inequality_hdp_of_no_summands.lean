-- Prove2me | solution 1 for RMT.matrix_bernstein_inequality_hdp_of_no_summands
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:04:57.026151+00:00
-- url     : https://prove2.me/submissions/7d7253d3-42d6-4387-9149-fb437250361a

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_d5.hex_9b.Thm_RMT_matrixBernsteinTailBound_nonneg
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
theorem _root_.solution {n : ℕ}
    (X : Fin 0 → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (K : ℝ) :
    matrix_bernstein_inequality_hdp X μ K := by
  intro hn _hindep _h_integrable _h_square_integrable _h_mean_zero _h_symmetric
    _h_norm_bound t ht
  have hsum_zero : ∀ ω, matrixBernsteinSum X ω = 0 := by
    intro ω
    simp [matrixBernsteinSum]
  have hvar_zero : matrixBernsteinVarianceProxy μ X = 0 := by
    simp [matrixBernsteinVarianceProxy, matrixBernsteinVarianceMatrix]
  by_cases htzero : t = 0
  · subst t
    have hprob_le_one :
        (μ {ω | ‖matrixBernsteinSum X ω‖ ≥ (0 : ℝ)}).toReal ≤ 1 := by
      have hmeasure :
          μ {ω | ‖matrixBernsteinSum X ω‖ ≥ (0 : ℝ)} ≤ μ Set.univ :=
        measure_mono (Set.subset_univ _)
      have hreal :=
        ENNReal.toReal_mono (measure_ne_top μ Set.univ) hmeasure
      simp [IsProbabilityMeasure.measure_univ] at hreal ⊢
    have htail_ge_one :
        1 ≤ matrixBernsteinTailBound n (matrixBernsteinVarianceProxy μ X) K 0 := by
      have hn_one : (1 : ℝ) ≤ n := by
        exact_mod_cast Nat.succ_le_of_lt hn
      rw [hvar_zero, matrixBernsteinTailBound]
      simp
      nlinarith
    exact hprob_le_one.trans htail_ge_one
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm htzero)
    have hset_empty : {ω | ‖matrixBernsteinSum X ω‖ ≥ t} = ∅ := by
      ext ω
      simp [hsum_zero ω, not_le.mpr htpos]
    rw [hset_empty]
    simpa using matrixBernsteinTailBound_nonneg n (matrixBernsteinVarianceProxy μ X) K t
end RMT
