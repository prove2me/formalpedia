-- Prove2me | solution 1 for RMT.expected_max_of_cgf_bound_at
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:59:34.778173+00:00
-- url     : https://prove2.me/submissions/9a5bb762-5e62-4e8a-80fc-9c613bec8bf1

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_b4.hex_5d.Thm_IsSubGaussianProcess_mono
import Theorems.hex_ea.hex_9a.Thm_P2M_abs_sup__le_sum_dbe2e7ef27ea
import Theorems.hex_a0.hex_50.Thm_SLT_MeasureInfrastructure_exp_mul_sup_prime_le_sum
import Theorems.hex_c9.hex_b3.Thm_mean_le_log_mgf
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
theorem _root_.solution {ι : Type*} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} {s : Finset ι} (hs : s.Nonempty) (hs_card : 2 ≤ s.card)
    {l a : ℝ} (hl : 0 < l)
    (hX_meas : ∀ i ∈ s, Measurable (X i))
    (hX_int_basic : ∀ i ∈ s, Integrable (X i) μ)
    (hX_cgf : ∀ i ∈ s, cgf (X i) μ l ≤ a)
    (hX_int_exp : ∀ i ∈ s, Integrable (fun ω => exp (l * X i ω)) μ) :
    ∫ ω, s.sup' hs (fun i => X i ω) ∂μ ≤ (1 / l) * (log s.card + a) := by
  set d := s.card with hd_def
  have hd_pos : 0 < d := Nat.lt_of_lt_of_le (by norm_num : 0 < 2) hs_card
  have hsup_int : Integrable (fun ω => s.sup' hs (fun i => X i ω)) μ := by
    refine Integrable.mono (integrable_finsetSum s (fun i hi => (hX_int_basic i hi).abs)) ?_ ?_
    · convert (Finset.measurable_sup' hs (fun i hi => hX_meas i hi)).aestronglyMeasurable using 1
      funext ω
      simp only [Finset.sup'_apply]
    · refine ae_of_all μ (fun ω => ?_)
      simp only [Real.norm_eq_abs]
      have h_sum_nonneg : 0 ≤ ∑ i ∈ s, |X i ω| :=
        Finset.sum_nonneg fun i _ => abs_nonneg _
      rw [abs_of_nonneg h_sum_nonneg]
      convert abs_sup'_le_sum hs (fun i => X i ω) using 2
  have hMGF_bound : ∀ i ∈ s, ∫ ω, exp (l * X i ω) ∂μ ≤ exp a := by
    intro i hi
    have hcgf := hX_cgf i hi
    unfold ProbabilityTheory.cgf at hcgf
    have h_exp_bound := exp_le_exp.mpr hcgf
    unfold ProbabilityTheory.mgf at h_exp_bound
    simp only [exp_log (integral_exp_pos (hX_int_exp i hi))] at h_exp_bound
    exact h_exp_bound
  have hsum_int : Integrable (fun ω => ∑ i ∈ s, exp (l * X i ω)) μ :=
    integrable_finsetSum s fun i hi => hX_int_exp i hi
  have hsup_exp_bound :
      ∫ ω, exp (l * s.sup' hs (fun i => X i ω)) ∂μ ≤ d * exp a := by
    calc
      ∫ ω, exp (l * s.sup' hs (fun i => X i ω)) ∂μ
          ≤ ∫ ω, ∑ i ∈ s, exp (l * X i ω) ∂μ := by
            apply integral_mono_of_nonneg
            · exact ae_of_all μ fun _ => (exp_pos _).le
            · exact hsum_int
            · exact ae_of_all μ fun ω => exp_mul_sup'_le_sum hs (fun i => X i ω) l
      _ = ∑ i ∈ s, ∫ ω, exp (l * X i ω) ∂μ :=
            integral_finsetSum s fun i hi => hX_int_exp i hi
      _ ≤ ∑ i ∈ s, exp a := Finset.sum_le_sum fun i hi => hMGF_bound i hi
      _ = d * exp a := by simp [Finset.sum_const, hd_def]
  have hsup_exp_int : Integrable (fun ω => exp (l * s.sup' hs (fun i => X i ω))) μ := by
    apply Integrable.mono' hsum_int
    · apply Measurable.aestronglyMeasurable
      apply Measurable.exp
      apply Measurable.const_mul
      convert Finset.measurable_sup' hs (fun i hi => hX_meas i hi) using 1
      funext ω
      simp only [Finset.sup'_apply]
    · refine ae_of_all μ (fun ω => ?_)
      simp only [Real.norm_eq_abs]
      rw [abs_of_pos (exp_pos _)]
      exact exp_mul_sup'_le_sum hs (fun i => X i ω) l
  have hsup_exp_pos : 0 < ∫ ω, exp (l * s.sup' hs (fun i => X i ω)) ∂μ :=
    integral_exp_pos hsup_exp_int
  have hlog_bound :
      log (∫ ω, exp (l * s.sup' hs (fun i => X i ω)) ∂μ) ≤ log d + a := by
    calc
      log (∫ ω, exp (l * s.sup' hs (fun i => X i ω)) ∂μ)
          ≤ log (d * exp a) := log_le_log hsup_exp_pos hsup_exp_bound
      _ = log d + log (exp a) := by
            rw [log_mul (by exact_mod_cast hd_pos.ne') (exp_pos a).ne']
      _ = log d + a := by rw [log_exp]
  calc
    ∫ ω, s.sup' hs (fun i => X i ω) ∂μ
        ≤ (1 / l) * log (∫ ω, exp (l * s.sup' hs (fun i => X i ω)) ∂μ) :=
          mean_le_log_mgf hsup_int hl hsup_exp_int
    _ ≤ (1 / l) * (log d + a) := by
          exact mul_le_mul_of_nonneg_left hlog_bound (le_of_lt (one_div_pos.mpr hl))
    _ = (1 / l) * (log s.card + a) := by rw [hd_def]
end RMT
