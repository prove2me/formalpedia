-- Prove2me | solution 1 for GMCPBandit.Regret.glm_score_subgaussian
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:26:03.885781+00:00
-- url     : https://prove2.me/submissions/6dd5d36f-e8de-4f6e-a7d0-24819e97e0ea

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Theorems.hex_22.hex_91.Thm_GMCPBandit_Regret_glm_score_mean_zero
import Theorems.hex_ec.hex_06.Thm_GMCPBandit_Regret_measurable_deriv_param

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

private lemma sg_measurable_score (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (Rmax : ℝ)
    (hglm : IsGLMFamily ν g Rmax)
    (hF : ∀ r ∈ Set.Icc (-Rmax) Rmax, Differentiable ℝ (fun η => negLogDens g r η)) (η : ℝ) :
    AEStronglyMeasurable (fun r => deriv (fun η => negLogDens g r η) η) ν := by
  classical
  have hm := measurable_deriv_param
    (fun r η => if r ∈ Set.Icc (-Rmax) Rmax then negLogDens g r η else 0) (by
      have hm : Measurable (fun p : ℝ × ℝ => negLogDens g p.1 p.2) := by
        unfold negLogDens
        exact (Real.measurable_log.comp hglm.measurable_g).neg
      exact Measurable.ite (measurableSet_Icc.preimage measurable_fst) hm measurable_const) (by
      intro r
      by_cases hr : r ∈ Set.Icc (-Rmax) Rmax
      · simpa [hr] using hF r hr
      · simp [hr])
  have hm2 := hm.comp (measurable_id.prodMk (measurable_const (a := η)))
  refine hm2.aestronglyMeasurable.congr ?_
  have hae : ∀ᵐ r ∂ν, r ∈ Set.Icc (-Rmax) Rmax := by rw [ae_iff]; exact hglm.concentrated
  filter_upwards [hae] with r hr
  simp only [Function.comp_apply, id, hr, if_true]

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (Rmax : ℝ)
    (hglm : IsGLMFamily ν g Rmax) (B σ : ℝ) (hB : 0 < B)
    (hF : ∀ r ∈ Set.Icc (-Rmax) Rmax,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun η => negLogDens g r η) ∧
      ∀ η : ℝ, |η| ≤ B → |deriv (fun η => negLogDens g r η) η| ≤ σ)
    (η : ℝ) (hη : |η| ≤ B) (c t : ℝ) :
    Integrable (fun r => Real.exp (t * (c * deriv (fun η => negLogDens g r η) η)) * g r η) ν ∧
    ∫ r, Real.exp (t * (c * deriv (fun η => negLogDens g r η) η)) * g r η ∂ν ≤
      Real.exp ((c * σ) ^ 2 * t ^ 2 / 2) := by
  classical
  set I := Set.Icc (-Rmax) Rmax with hI
  have hae : ∀ᵐ r ∂ν, r ∈ I := by rw [ae_iff]; exact hglm.concentrated
  have hR := hglm.Rmax_pos
  have hσ : 0 ≤ σ := le_trans (abs_nonneg _) ((hF 0 (by simp [hI]; linarith)).2 0 (by simp [hB.le]))
  set ψ : ℝ → ℝ := fun r => c * deriv (fun η => negLogDens g r η) η with hψ
  have hψm : AEStronglyMeasurable ψ ν :=
    (sg_measurable_score ν g Rmax hglm (fun r hr => (hF r hr).1.differentiable (by simp)) η).const_mul c
  set f : ℝ → ENNReal := fun r => ENNReal.ofReal (g r η) with hf
  have hfm : Measurable f :=
    ENNReal.measurable_ofReal.comp (hglm.measurable_g.comp (measurable_id.prodMk measurable_const))
  set μ := ν.withDensity f with hμ
  have hg0 : ∀ᵐ r ∂ν, 0 ≤ g r η := hae.mono fun r hr => (hglm.pos r hr η).le
  have hint : ∀ φ : ℝ → ℝ, ∫ r, φ r ∂μ = ∫ r, φ r * g r η ∂ν := by
    intro φ
    rw [hμ, integral_withDensity_eq_integral_toReal_smul hfm
      (Filter.Eventually.of_forall fun r => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [hg0] with r hr
    simp [hf, ENNReal.toReal_ofReal hr, mul_comm]
  have : IsProbabilityMeasure μ := by
    constructor
    rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hf,
      ← ofReal_integral_eq_lintegral_ofReal (hglm.integrable η) hg0, hglm.normalized η,
      ENNReal.ofReal_one]
  have hac : μ ≪ ν := withDensity_absolutelyContinuous ν f
  have hbd : ∀ᵐ r ∂μ, ψ r ∈ Set.Icc (-(|c| * σ)) (|c| * σ) := by
    refine hac.ae_le (hae.mono fun r hr => ?_)
    have h1 := (hF r hr).2 η hη
    simp only [hψ, Set.mem_Icc, ← abs_le, abs_mul]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
  have hψμ : AEMeasurable ψ μ := (hψm.aemeasurable).mono_ac hac
  have hmean : μ[ψ] = 0 := by
    rw [hint]
    simp only [hψ, mul_assoc]
    rw [integral_const_mul, glm_score_mean_zero ν g Rmax hglm B σ hB hF η hη, mul_zero]
  have hsg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hψμ hbd hmean
  have hcoef : (((‖|c| * σ - -(|c| * σ)‖₊ / 2) ^ 2 : NNReal) : ℝ) = (c * σ) ^ 2 := by
    push_cast
    rw [Real.norm_eq_abs, show |c| * σ - -(|c| * σ) = 2 * (|c| * σ) by ring,
      abs_of_nonneg (by positivity)]
    rw [show 2 * (|c| * σ) / 2 = |c| * σ by ring, mul_pow, sq_abs]; ring
  have hI1 := hsg.integrable_exp_mul t
  have hM := hsg.mgf_le t
  rw [hcoef] at hM
  constructor
  · rw [hμ, integrable_withDensity_iff_integrable_smul' hfm (Filter.Eventually.of_forall fun r => by simp [hf])] at hI1
    refine hI1.congr ?_
    filter_upwards [hg0] with r hr
    simp [hf, ENNReal.toReal_ofReal hr, mul_comm, hψ]
  · simp only [mgf] at hM
    rw [hint] at hM
    simpa [hψ] using hM

