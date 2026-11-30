-- Prove2me | solution 1 for RMT.sampleCovarianceDeviationOperatorNorm_expectation_hdp_bound_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:01:35.272159+00:00
-- url     : https://prove2.me/submissions/22e91b4c-c656-455b-b20a-733b605dc27b

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_81.hex_e0.Thm_RMT_norm_le_one_of_mem_euclideanUnitBall
import Theorems.hex_25.hex_21.Thm_RMT_MatrixBilinearNet_domainNet_nonempty_of_pos
import Theorems.hex_36.hex_dc.Thm_RMT_exists_quarter_centeredMatrixBilinearNet
import Theorems.hex_10.hex_c3.Thm_RMT_sampleCovarianceDeviationOperatorNorm_le_two_mul_signed_sup_of_quarter_centered_net
import Theorems.hex_59.hex_77.Thm_RMT_CenteredMatrixBilinearNet_signedDomain_card_ge_two_of_pos
import Theorems.hex_e2.hex_dd.Thm_RMT_CenteredMatrixBilinearNet_log_signedDomain_card_le
import Theorems.hex_33.hex_76.Thm_RMT_hdpHansonWrightConstant_pos
import Theorems.hex_ec.hex_68.Thm_RMT_HasIndependentMeanZeroSubGaussianUpperTriangle_measurable
import Theorems.hex_1e.hex_a5.Thm_RMT_fixed_vector_matrix_apply_sq_sub_scaled_dim_cgf_le_hdp
import Theorems.hex_ad.hex_4f.Thm_RMT_fixed_vector_matrix_apply_sq_sub_scaled_dim_integrable_exp_hdp
import Theorems.hex_a9.hex_67.Thm_RMT_fixed_vector_matrix_apply_sq_sub_scaled_dim_integrable_hdp
import Theorems.hex_fa.hex_9d.Thm_RMT_fixed_vector_matrix_apply_sq_sub_scaled_dim_measurable
import Theorems.hex_58.hex_66.Thm_RMT_expected_max_of_cgf_bound_at
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_b4.hex_5d.Thm_IsSubGaussianProcess_mono
import Theorems.hex_ea.hex_9a.Thm_P2M_abs_sup__le_sum_dbe2e7ef27ea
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
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {A : Fin m → Fin n → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hA : HasIndependentMeanZeroIsotropicSubGaussianRows A μ)
    {K : ℝ} (hK_def : K = maxMatrixRowSubGaussianPsi2Norm A μ) (hK : 0 < K) :
    ∫ ω, sampleCovarianceDeviationOperatorNorm (randomMatrix A ω) ∂μ ≤
      152 * hdpHansonWrightConstant * K ^ 2 *
        (√((n : ℝ) / (m : ℝ)) + (n : ℝ) / (m : ℝ)) := by
  obtain ⟨N, hN_domain, _hN_codomain⟩ := exists_quarter_centeredMatrixBilinearNet n n
  let signed : Finset (EuclideanSpace ℝ (Fin n) × Bool) := N.signedDomain
  let Z : EuclideanSpace ℝ (Fin n) × Bool → Ω → ℝ :=
    fun q ω => signedSampleCovarianceDeviationValue (randomMatrix A ω) q
  have hdomain_nonempty : N.domainNet.Nonempty :=
    N.toMatrixBilinearNet.domainNet_nonempty_of_pos hn
  have hsigned_nonempty : signed.Nonempty := by
    exact hdomain_nonempty.product ⟨true, Finset.mem_univ true⟩
  have hsigned_card : 2 ≤ signed.card := by
    simpa [signed] using N.signedDomain_card_ge_two_of_pos hn
  let R : ℝ := log (signed.card : ℝ)
  let C0 : ℝ := hdpHansonWrightConstant
  let V : ℝ := C0 * K ^ 4 / (m : ℝ)
  let L : ℝ := (m : ℝ) / (2 * C0 * K ^ 2)
  have hmR_pos : 0 < (m : ℝ) := by exact_mod_cast hm
  have hC0_pos : 0 < C0 := by
    dsimp [C0]
    exact hdpHansonWrightConstant_pos
  have hC0_nonneg : 0 ≤ C0 := hC0_pos.le
  have hC0_ge_one : 1 ≤ C0 := by
    dsimp [C0, hdpHansonWrightConstant]
    nlinarith [one_le_exp (by norm_num : (0 : ℝ) ≤ 1), sq_nonneg (exp 1)]
  have hV_pos : 0 < V := by
    dsimp [V]
    positivity
  have hV_nonneg : 0 ≤ V := hV_pos.le
  have hL_pos : 0 < L := by
    dsimp [L]
    positivity
  have hL_nonneg : 0 ≤ L := hL_pos.le
  have hR_pos : 0 < R := by
    dsimp [R]
    exact log_pos (by exact_mod_cast hsigned_card)
  have hR_nonneg : 0 ≤ R := hR_pos.le
  have hR_le : R ≤ 19 * (n : ℝ) := by
    simpa [R, signed] using N.log_signedDomain_card_le hn hN_domain
  have hZ_meas : ∀ q ∈ signed, Measurable (Z q) := by
    intro q hq
    have hbase :=
      fixed_vector_matrix_apply_sq_sub_scaled_dim_measurable
        (A := A) hA.measurable q.1
    by_cases hsign : q.2
    · simpa [Z, signedSampleCovarianceDeviationValue, hsign] using hbase
    · convert hbase.neg using 1
      funext ω
      simp [Z, signedSampleCovarianceDeviationValue, hsign]
  have hZ_int : ∀ q ∈ signed, Integrable (Z q) μ := by
    intro q hq
    have hbase :=
      fixed_vector_matrix_apply_sq_sub_scaled_dim_integrable_hdp
        (m := m) (n := n) hm (A := A) (μ := μ) hA hK_def (x := q.1)
    by_cases hsign : q.2
    · simpa [Z, signedSampleCovarianceDeviationValue, hsign] using hbase
    · convert hbase.neg using 1
      funext ω
      simp [Z, signedSampleCovarianceDeviationValue, hsign]
  have hZ_cgf_at :
      ∀ q ∈ signed, ∀ l : ℝ, 0 < l → l ≤ L →
        cgf (Z q) μ l ≤ V * l ^ 2 := by
    intro q hq l hl_pos hl_le
    have hq_domain : q.1 ∈ N.domainNet := by
      have hq' : q ∈ N.domainNet ×ˢ (Finset.univ : Finset Bool) := by
        simpa [signed, CenteredMatrixBilinearNet.signedDomain] using hq
      exact (Finset.mem_product.mp hq').1
    have hx_norm : ‖q.1‖ ≤ 1 :=
      norm_le_one_of_mem_euclideanUnitBall (N.domain_subset_unitBall hq_domain)
    have hl_abs : |l| ≤ (m : ℝ) / (2 * hdpHansonWrightConstant * K ^ 2) := by
      simpa [L, C0, abs_of_nonneg hl_pos.le] using hl_le
    by_cases hsign : q.2
    · have hbase :=
        fixed_vector_matrix_apply_sq_sub_scaled_dim_cgf_le_hdp
          (m := m) (n := n) hm (A := A) (μ := μ) hA hK_def hK hl_abs hx_norm
      simpa [Z, V, C0, signedSampleCovarianceDeviationValue, hsign, mul_assoc,
        mul_left_comm, mul_comm, div_eq_mul_inv] using hbase
    · have hl_abs_neg : |-l| ≤ (m : ℝ) / (2 * hdpHansonWrightConstant * K ^ 2) := by
        simpa [abs_neg] using hl_abs
      have hbase :=
        fixed_vector_matrix_apply_sq_sub_scaled_dim_cgf_le_hdp
          (m := m) (n := n) hm (A := A) (μ := μ) hA hK_def hK hl_abs_neg hx_norm
      have hcgf_neg :
          cgf (Z q) μ l =
            cgf
              (fun ω => (m : ℝ)⁻¹ * ‖(randomMatrix A ω).toEuclideanLin q.1‖ ^ 2 -
                ‖q.1‖ ^ 2) μ (-l) := by
        unfold cgf mgf
        congr 1
        apply integral_congr_ae
        filter_upwards with ω
        congr 1
        simp [Z, signedSampleCovarianceDeviationValue, hsign]
        ring
      rw [hcgf_neg]
      simpa [V, C0, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using hbase
  have hZ_int_exp_at :
      ∀ q ∈ signed, ∀ l : ℝ, 0 < l → l ≤ L →
        Integrable (fun ω => exp (l * Z q ω)) μ := by
    intro q hq l hl_pos hl_le
    have hq_domain : q.1 ∈ N.domainNet := by
      have hq' : q ∈ N.domainNet ×ˢ (Finset.univ : Finset Bool) := by
        simpa [signed, CenteredMatrixBilinearNet.signedDomain] using hq
      exact (Finset.mem_product.mp hq').1
    have hx_norm : ‖q.1‖ ≤ 1 :=
      norm_le_one_of_mem_euclideanUnitBall (N.domain_subset_unitBall hq_domain)
    have hl_abs : |l| ≤ (m : ℝ) / (2 * hdpHansonWrightConstant * K ^ 2) := by
      simpa [L, C0, abs_of_nonneg hl_pos.le] using hl_le
    by_cases hsign : q.2
    · have hbase :=
        fixed_vector_matrix_apply_sq_sub_scaled_dim_integrable_exp_hdp
          (m := m) (n := n) hm (A := A) (μ := μ) hA hK_def hK hl_abs hx_norm
      simpa [Z, signedSampleCovarianceDeviationValue, hsign] using hbase
    · have hl_abs_neg : |-l| ≤ (m : ℝ) / (2 * hdpHansonWrightConstant * K ^ 2) := by
        simpa [abs_neg] using hl_abs
      have hbase :=
        fixed_vector_matrix_apply_sq_sub_scaled_dim_integrable_exp_hdp
          (m := m) (n := n) hm (A := A) (μ := μ) hA hK_def hK hl_abs_neg hx_norm
      convert hbase using 1
      funext ω
      simp [Z, signedSampleCovarianceDeviationValue, hsign]
      ring
  have hsup_int : Integrable (fun ω => signed.sup' hsigned_nonempty (fun q => Z q ω)) μ := by
    refine Integrable.mono
      (integrable_finsetSum signed (fun q hq => (hZ_int q hq).abs)) ?_ ?_
    · convert (Finset.measurable_sup' hsigned_nonempty (fun q hq => hZ_meas q hq)).aestronglyMeasurable using 1
      funext ω
      simp only [Finset.sup'_apply]
    · refine ae_of_all μ (fun ω => ?_)
      simp only [Real.norm_eq_abs]
      have h_sum_nonneg : 0 ≤ ∑ q ∈ signed, |Z q ω| :=
        Finset.sum_nonneg fun q _ => abs_nonneg _
      rw [abs_of_nonneg h_sum_nonneg]
      convert abs_sup'_le_sum hsigned_nonempty (fun q => Z q ω) using 2
  have hcov_nonneg :
      0 ≤ᵐ[μ] fun ω => sampleCovarianceDeviationOperatorNorm (randomMatrix A ω) :=
    ae_of_all μ fun _ => norm_nonneg _
  have hcov_le_sup :
      (fun ω => sampleCovarianceDeviationOperatorNorm (randomMatrix A ω)) ≤ᵐ[μ]
        fun ω => 2 * signed.sup' hsigned_nonempty (fun q => Z q ω) := by
    refine ae_of_all μ (fun ω => ?_)
    have hdet :=
      sampleCovarianceDeviationOperatorNorm_le_two_mul_signed_sup_of_quarter_centered_net
        (A := randomMatrix A ω) (N := N) hdomain_nonempty
    simpa [signed, Z, CenteredMatrixBilinearNet.signedDomain] using hdet
  have hcov_le_expect_sup :
      ∫ ω, sampleCovarianceDeviationOperatorNorm (randomMatrix A ω) ∂μ ≤
        2 * ∫ ω, signed.sup' hsigned_nonempty (fun q => Z q ω) ∂μ := by
    calc
      ∫ ω, sampleCovarianceDeviationOperatorNorm (randomMatrix A ω) ∂μ
          ≤ ∫ ω, 2 * signed.sup' hsigned_nonempty (fun q => Z q ω) ∂μ :=
            integral_mono_of_nonneg hcov_nonneg (hsup_int.const_mul 2) hcov_le_sup
      _ = 2 * ∫ ω, signed.sup' hsigned_nonempty (fun q => Z q ω) ∂μ := by
            rw [integral_const_mul]
  have hsup_bound_at : ∀ l : ℝ, 0 < l → l ≤ L →
      ∫ ω, signed.sup' hsigned_nonempty (fun q => Z q ω) ∂μ ≤
        (1 / l) * (R + V * l ^ 2) := by
    intro l hl_pos hl_le
    have hmax :=
      expected_max_of_cgf_bound_at
        (μ := μ) (X := Z) (s := signed) hsigned_nonempty hsigned_card
        (l := l) (a := V * l ^ 2) hl_pos hZ_meas hZ_int
        (fun q hq => hZ_cgf_at q hq l hl_pos hl_le)
        (fun q hq => hZ_int_exp_at q hq l hl_pos hl_le)
    simpa [R] using hmax
  have hratio_nonneg : 0 ≤ (n : ℝ) / (m : ℝ) := by positivity
  have hsqrt_ratio_nonneg : 0 ≤ √((n : ℝ) / (m : ℝ)) := sqrt_nonneg _
  have htarget_nonneg :
      0 ≤ 152 * C0 * K ^ 2 * (√((n : ℝ) / (m : ℝ)) + (n : ℝ) / (m : ℝ)) := by
    positivity
  by_cases hsmall : R ≤ V * L ^ 2
  · let l : ℝ := √(R / V)
    have hl_pos : 0 < l := by
      dsimp [l]
      exact sqrt_pos.mpr (div_pos hR_pos hV_pos)
    have hl_sq : l ^ 2 = R / V := by
      dsimp [l]
      exact sq_sqrt (div_nonneg hR_nonneg hV_nonneg)
    have hR_eq : R = V * l ^ 2 := by
      rw [hl_sq]
      field_simp [hV_pos.ne']
    have hl_le : l ≤ L := by
      rw [sqrt_le_left hL_nonneg]
      calc
        R / V ≤ (V * L ^ 2) / V :=
          div_le_div_of_nonneg_right hsmall hV_nonneg
        _ = L ^ 2 := by field_simp [hV_pos.ne']
    have hsup_bound := hsup_bound_at l hl_pos hl_le
    have hsup_sqrt :
        ∫ ω, signed.sup' hsigned_nonempty (fun q => Z q ω) ∂μ ≤ 2 * √(V * R) := by
      have hVl_nonneg : 0 ≤ V * l := mul_nonneg hV_nonneg hl_pos.le
      have hsqrt_eq : √(V * R) = V * l := by
        have hVR_eq : V * R = (V * l) ^ 2 := by
          rw [hR_eq]
          ring
        rw [hVR_eq, sqrt_sq hVl_nonneg]
      calc
        ∫ ω, signed.sup' hsigned_nonempty (fun q => Z q ω) ∂μ
            ≤ (1 / l) * (R + V * l ^ 2) := hsup_bound
        _ = 2 * √(V * R) := by
          rw [← hR_eq, hsqrt_eq]
          field_simp [hl_pos.ne']
          nlinarith [hR_eq]
    have hcov_sqrt :
        ∫ ω, sampleCovarianceDeviationOperatorNorm (randomMatrix A ω) ∂μ ≤
          4 * √(V * R) := by
      calc
        ∫ ω, sampleCovarianceDeviationOperatorNorm (randomMatrix A ω) ∂μ
            ≤ 2 * ∫ ω, signed.sup' hsigned_nonempty (fun q => Z q ω) ∂μ :=
              hcov_le_expect_sup
        _ ≤ 2 * (2 * √(V * R)) :=
              mul_le_mul_of_nonneg_left hsup_sqrt (by norm_num)
        _ = 4 * √(V * R) := by ring
    have hsqrt_bound :
        √(V * R) ≤ 38 * C0 * K ^ 2 * √((n : ℝ) / (m : ℝ)) := by
      have hright_nonneg : 0 ≤ 38 * C0 * K ^ 2 * √((n : ℝ) / (m : ℝ)) := by
        positivity
      rw [sqrt_le_left hright_nonneg]
      calc
        V * R ≤ (C0 * K ^ 4 / (m : ℝ)) * (19 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hR_le hV_nonneg
        _ ≤ (38 * C0 * K ^ 2 * √((n : ℝ) / (m : ℝ))) ^ 2 := by
          have hmain : (19 : ℝ) ≤ C0 * 38 ^ 2 := by
            nlinarith [hC0_ge_one]
          have hnm_sqrt_sq : (√((n : ℝ) / (m : ℝ))) ^ 2 = (n : ℝ) / (m : ℝ) :=
            sq_sqrt hratio_nonneg
          rw [mul_pow, mul_pow, hnm_sqrt_sq]
          field_simp [hmR_pos.ne']
          exact hmain
    calc
      ∫ ω, sampleCovarianceDeviationOperatorNorm (randomMatrix A ω) ∂μ
          ≤ 4 * √(V * R) := hcov_sqrt
      _ ≤ 4 * (38 * C0 * K ^ 2 * √((n : ℝ) / (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hsqrt_bound (by norm_num)
      _ = 152 * C0 * K ^ 2 * √((n : ℝ) / (m : ℝ)) := by ring
      _ ≤ 152 * C0 * K ^ 2 * (√((n : ℝ) / (m : ℝ)) + (n : ℝ) / (m : ℝ)) := by
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hratio_nonneg)
              (by positivity)
      _ = 152 * hdpHansonWrightConstant * K ^ 2 *
          (√((n : ℝ) / (m : ℝ)) + (n : ℝ) / (m : ℝ)) := by
            dsimp [C0]
  · have hlarge : V * L ^ 2 < R := lt_of_not_ge hsmall
    have hsup_bound := hsup_bound_at L hL_pos le_rfl
    have hsup_linear :
        ∫ ω, signed.sup' hsigned_nonempty (fun q => Z q ω) ∂μ ≤ 2 * R / L := by
      calc
        ∫ ω, signed.sup' hsigned_nonempty (fun q => Z q ω) ∂μ
            ≤ (1 / L) * (R + V * L ^ 2) := hsup_bound
        _ ≤ (1 / L) * (R + R) := by
              have hadd : R + V * L ^ 2 ≤ R + R := by linarith
              exact mul_le_mul_of_nonneg_left hadd
                (le_of_lt (one_div_pos.mpr hL_pos))
        _ = 2 * R / L := by ring
    have hcov_linear :
        ∫ ω, sampleCovarianceDeviationOperatorNorm (randomMatrix A ω) ∂μ ≤
          4 * R / L := by
      calc
        ∫ ω, sampleCovarianceDeviationOperatorNorm (randomMatrix A ω) ∂μ
            ≤ 2 * ∫ ω, signed.sup' hsigned_nonempty (fun q => Z q ω) ∂μ :=
              hcov_le_expect_sup
        _ ≤ 2 * (2 * R / L) := mul_le_mul_of_nonneg_left hsup_linear (by norm_num)
        _ = 4 * R / L := by ring
    calc
      ∫ ω, sampleCovarianceDeviationOperatorNorm (randomMatrix A ω) ∂μ
          ≤ 4 * R / L := hcov_linear
      _ = 8 * C0 * K ^ 2 * R / (m : ℝ) := by
            dsimp [L]
            field_simp [hmR_pos.ne', hK.ne', hC0_pos.ne']
            ring
      _ ≤ 8 * C0 * K ^ 2 * (19 * (n : ℝ)) / (m : ℝ) := by
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hR_le (by positivity)) hmR_pos.le
      _ ≤ 152 * C0 * K ^ 2 * ((n : ℝ) / (m : ℝ)) := by
            have hnum : (8 : ℝ) * 19 ≤ 152 := by norm_num
            field_simp [hmR_pos.ne']
            exact hnum
      _ ≤ 152 * C0 * K ^ 2 * (√((n : ℝ) / (m : ℝ)) + (n : ℝ) / (m : ℝ)) := by
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hsqrt_ratio_nonneg)
              (by positivity)
      _ = 152 * hdpHansonWrightConstant * K ^ 2 *
          (√((n : ℝ) / (m : ℝ)) + (n : ℝ) / (m : ℝ)) := by
            dsimp [C0]
end RMT
