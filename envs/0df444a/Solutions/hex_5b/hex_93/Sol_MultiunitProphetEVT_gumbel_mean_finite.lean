-- Prove2me | solution 1 for MultiunitProphetEVT.gumbel_mean_finite
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:46:34.065554+00:00
-- url     : https://prove2.me/submissions/eba78189-537d-49a8-8942-c0ab05457418

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Theorems.hex_d7.hex_0e.Thm_MultiunitProphetEVT_gumbel_tail_integral

open MultiunitProphetEVT MeasureTheory ProbabilityTheory Filter Set

private lemma meas_Ioi_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    μ (Ioi t) = ENNReal.ofReal (tailF μ t) := by
  have h1 : Ioi t = (Iic t)ᶜ := by ext; simp
  rw [h1, prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_cdf, tailF,
    ENNReal.ofReal_sub _ (cdf_nonneg μ t), ENNReal.ofReal_one]

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF 0)) :
    Integrable (fun x : ℝ => x) μ := by
  obtain ⟨hint, -⟩ := gumbel_tail_integral μ hμ hD
  have hnn : 0 ≤ᵐ[μ] (fun x : ℝ => x) := by
    rw [EventuallyLE, ae_iff]
    have : {a : ℝ | ¬ (0 : ℝ → ℝ) a ≤ a} = Iio 0 := by ext; simp
    rw [this]; exact hμ
  refine ⟨aestronglyMeasurable_id, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hnn]
  rw [lintegral_eq_lintegral_meas_lt μ hnn aemeasurable_id]
  have heq : ∀ t : ℝ, μ {a : ℝ | t < a} = ENNReal.ofReal (tailF μ t) := fun t => meas_Ioi_eq μ t
  simp_rw [heq]
  have hF : 0 ≤ᵐ[volume.restrict (Ioi 0)] tailF μ :=
    Eventually.of_forall (fun t => by
      simp only [Pi.zero_apply, tailF]; linarith [cdf_le_one μ t])
  rw [← ofReal_integral_eq_lintegral_ofReal (hint 0) hF]
  exact ENNReal.ofReal_lt_top
