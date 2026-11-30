-- Prove2me | solution 1 for RMT.matrixBernstein_norm_tail_le_of_zero_variance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:06:04.893643+00:00
-- url     : https://prove2.me/submissions/4cf1a280-5590-4861-bd6e-090eaf179277

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_d5.hex_9b.Thm_RMT_matrixBernsteinTailBound_nonneg
import Theorems.hex_97.hex_13.Thm_RMT_matrixLargestEigenvalue_of_isHermitian
import Theorems.hex_d6.hex_80.Thm_RMT_matrixBernsteinSum_ae_eq_zero_of_varianceProxy_eq_zero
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
    {n N : ℕ} (hn : 0 < n)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K t : ℝ}
    (hσ : matrixBernsteinVarianceProxy μ X = 0) (ht : 0 ≤ t)
    (h_square_integrable : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian) :
    (μ {ω | ‖matrixBernsteinSum X ω‖ ≥ t}).toReal ≤
      matrixBernsteinTailBound n (matrixBernsteinVarianceProxy μ X) K t := by
  have hsum_zero :
      ∀ᵐ ω ∂μ, matrixBernsteinSum X ω = 0 :=
    matrixBernsteinSum_ae_eq_zero_of_varianceProxy_eq_zero
      X μ h_square_integrable hX_symmetric hσ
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
      rw [hσ, matrixBernsteinTailBound]
      simp
      nlinarith
    exact hprob_le_one.trans htail_ge_one
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm htzero)
    have hnot_event :
        ∀ᵐ ω ∂μ, ω ∉ {ω | ‖matrixBernsteinSum X ω‖ ≥ t} := by
      filter_upwards [hsum_zero] with ω hω
      simp [hω, not_le.mpr htpos]
    have hmeasure_zero : μ {ω | ‖matrixBernsteinSum X ω‖ ≥ t} = 0 :=
      (measure_eq_zero_iff_ae_notMem).2 hnot_event
    rw [hmeasure_zero]
    simpa using matrixBernsteinTailBound_nonneg n (matrixBernsteinVarianceProxy μ X) K t
end RMT
