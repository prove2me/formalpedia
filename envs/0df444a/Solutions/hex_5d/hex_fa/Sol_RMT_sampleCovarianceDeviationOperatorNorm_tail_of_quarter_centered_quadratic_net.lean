-- Prove2me | solution 1 for RMT.sampleCovarianceDeviationOperatorNorm_tail_of_quarter_centered_quadratic_net
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:02:11.697902+00:00
-- url     : https://prove2.me/submissions/347307e0-bc3c-4f14-aa75-4a68b9781ef0

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_81.hex_e0.Thm_RMT_norm_le_one_of_mem_euclideanUnitBall
import Theorems.hex_85.hex_59.Thm_RMT_sampleCovarianceDeviationOperatorNorm_event_subset_quarter_centered_quadratic_net
import Theorems.hex_64.hex_be.Thm_RMT_fixed_vector_matrix_apply_sq_sub_scaled_dim_tail_hdp
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply


attribute [local simp] RMT.randomMatrix_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution
    {m n : ℕ} (hm : 0 < m)
    {A : Fin m → Fin n → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (N : CenteredMatrixBilinearNet n n (1 / 4))
    (hA : HasIndependentMeanZeroIsotropicSubGaussianRows A μ)
    {K u : ℝ} (hK_def : K = maxMatrixRowSubGaussianPsi2Norm A μ)
    (hK : 0 < K) (hu : 0 < u) :
    (μ {ω | 2 * u < sampleCovarianceDeviationOperatorNorm (randomMatrix A ω)}).toReal ≤
      2 * (N.domainNet.card : ℝ) *
        exp (-(1 / (4 * hdpHansonWrightConstant)) *
          min (((m : ℝ) * u) ^ 2 / (K ^ 4 * (m : ℝ))) (((m : ℝ) * u) / K ^ 2)) := by
  let tailEvent : EuclideanSpace ℝ (Fin n) → Set Ω :=
    fun x => {ω |
      (m : ℝ) * u <
        |‖(randomMatrix A ω).toEuclideanLin x‖ ^ 2 - (m : ℝ) * ‖x‖ ^ 2|}
  have hmR_pos : 0 < (m : ℝ) := by exact_mod_cast hm
  have hthreshold_pos : 0 < (m : ℝ) * u := mul_pos hmR_pos hu
  have hsubset :
      {ω | 2 * u < sampleCovarianceDeviationOperatorNorm (randomMatrix A ω)} ⊆
        ⋃ x ∈ N.domainNet, tailEvent x := by
    intro ω hω
    have hdet :=
      sampleCovarianceDeviationOperatorNorm_event_subset_quarter_centered_quadratic_net
        (A := A) (u := u) N hu.le hω
    rcases Set.mem_iUnion₂.mp hdet with ⟨x, hx, hmem⟩
    let a : ℝ := ‖(randomMatrix A ω).toEuclideanLin x‖ ^ 2
    let b : ℝ := ‖x‖ ^ 2
    have hmem' : u < |(m : ℝ)⁻¹ * a - b| := by
      simpa [a, b] using hmem
    have hmul : (m : ℝ) * u < (m : ℝ) * |(m : ℝ)⁻¹ * a - b| :=
      mul_lt_mul_of_pos_left hmem' hmR_pos
    have hscale : (m : ℝ) * |(m : ℝ)⁻¹ * a - b| =
        |a - (m : ℝ) * b| := by
      have hinner :
          (m : ℝ) * ((m : ℝ)⁻¹ * a - b) = a - (m : ℝ) * b := by
        field_simp [hmR_pos.ne']
      have hmul_abs :
          |(m : ℝ) * ((m : ℝ)⁻¹ * a - b)| =
            (m : ℝ) * |(m : ℝ)⁻¹ * a - b| := by
        rw [abs_mul, abs_of_pos hmR_pos]
      rw [← hmul_abs, hinner]
    exact Set.mem_iUnion₂.mpr ⟨x, hx, by
      have : (m : ℝ) * u < |a - (m : ℝ) * b| := by simpa [hscale] using hmul
      simpa [tailEvent, a, b] using this⟩
  have htail_each :
      ∀ x ∈ N.domainNet, μ.real (tailEvent x) ≤
        2 * exp (-(1 / (4 * hdpHansonWrightConstant)) *
          min (((m : ℝ) * u) ^ 2 / (K ^ 4 * (m : ℝ))) (((m : ℝ) * u) / K ^ 2)) := by
    intro x hx
    have hx_norm : ‖x‖ ≤ 1 :=
      norm_le_one_of_mem_euclideanUnitBall (N.domain_subset_unitBall hx)
    have hmono :
        μ.real (tailEvent x) ≤
          (μ {ω |
            (m : ℝ) * u ≤
              |‖(randomMatrix A ω).toEuclideanLin x‖ ^ 2 - (m : ℝ) * ‖x‖ ^ 2|}).toReal := by
      refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono ?_)
      intro ω hω
      exact le_of_lt (by simpa [tailEvent] using hω)
    exact hmono.trans
      (fixed_vector_matrix_apply_sq_sub_scaled_dim_tail_hdp
        (m := m) (n := n) hm (A := A) (μ := μ) hA hK_def hK hthreshold_pos hx_norm)
  calc
    (μ {ω | 2 * u < sampleCovarianceDeviationOperatorNorm (randomMatrix A ω)}).toReal
        ≤ μ.real (⋃ x ∈ N.domainNet, tailEvent x) := by
          simpa [Measure.real] using
            ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsubset)
    _ ≤ ∑ x ∈ N.domainNet, μ.real (tailEvent x) :=
          measureReal_biUnion_finset_le N.domainNet tailEvent
    _ ≤ ∑ x ∈ N.domainNet,
          2 * exp (-(1 / (4 * hdpHansonWrightConstant)) *
            min (((m : ℝ) * u) ^ 2 / (K ^ 4 * (m : ℝ))) (((m : ℝ) * u) / K ^ 2)) := by
          exact Finset.sum_le_sum fun x hx => htail_each x hx
    _ = (N.domainNet.card : ℝ) *
          (2 * exp (-(1 / (4 * hdpHansonWrightConstant)) *
            min (((m : ℝ) * u) ^ 2 / (K ^ 4 * (m : ℝ))) (((m : ℝ) * u) / K ^ 2))) := by
          simp [nsmul_eq_mul]
    _ = 2 * (N.domainNet.card : ℝ) *
          exp (-(1 / (4 * hdpHansonWrightConstant)) *
            min (((m : ℝ) * u) ^ 2 / (K ^ 4 * (m : ℝ))) (((m : ℝ) * u) / K ^ 2)) := by
          ring
end RMT
