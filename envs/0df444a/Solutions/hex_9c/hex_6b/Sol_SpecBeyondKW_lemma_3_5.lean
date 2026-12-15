-- Prove2me | solution 1 for SpecBeyondKW.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T13:19:55.616592+00:00
-- url     : https://prove2.me/submissions/47124275-c97a-4ec2-9864-5389bf5c5f6b

import Mathlib
import Definitions.hex_4a.hex_fd.Def_SpecBeyondKW_SubGamma

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

open SpecBeyondKW in
theorem solution {I : Type*} [MeasurableSpace I] (π : Measure I) [IsProbabilityMeasure π]
    (κ : ProbabilityTheory.Kernel I ℝ) [ProbabilityTheory.IsMarkovKernel κ] (v c mu : ℝ)
    (hsub : ∀ i, IsSubGamma (κ i) id v c) (hmean : ∀ i, ∫ x, x ∂(κ i) = mu) :
    IsSubGamma (π.bind κ) id v c := by
  have hκm : AEMeasurable (fun i => κ i) π := κ.measurable.aemeasurable
  have : IsProbabilityMeasure (π.bind κ) :=
    isProbabilityMeasure_bind hκm (ae_of_all _ fun i => inferInstance)
  have hb : ∀ i t, c * |t| < 1 → Integrable (fun x => Real.exp (t * (x - mu))) (κ i) ∧
      ∫ x, Real.exp (t * (x - mu)) ∂(κ i) ≤ Real.exp (v * t ^ 2 / (2 * (1 - c * |t|))) := by
    intro i t ht
    have h := (hsub i).2.2 t ht
    simp only [id] at h
    rw [hmean i] at h
    exact h
  have hlb : ∀ t, c * |t| < 1 →
      ∫⁻ x, ENNReal.ofReal (Real.exp (t * (x - mu))) ∂(π.bind κ)
        ≤ ENNReal.ofReal (Real.exp (v * t ^ 2 / (2 * (1 - c * |t|)))) := by
    intro t ht
    rw [Measure.lintegral_bind hκm (by fun_prop)]
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal (Real.exp (v * t ^ 2 / (2 * (1 - c * |t|)))))
      fun i => ?_).trans (le_of_eq ?_)
    · obtain ⟨hi, hle⟩ := hb i t ht
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (ae_of_all _ fun x => (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal hle
    · simp
  have hint : ∀ t, c * |t| < 1 →
      Integrable (fun x => Real.exp (t * (x - mu))) (π.bind κ) := by
    intro t ht
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (Real.exp_pos _).le)]
    exact (hlb t ht).trans_lt ENNReal.ofReal_lt_top
  set t₀ : ℝ := 1 / (|c| + 1) with ht₀
  have ht₀pos : 0 < t₀ := by positivity
  have hct : ∀ s : ℝ, |s| = t₀ → c * |s| < 1 := by
    intro s hs
    rw [hs, ht₀, mul_one_div, div_lt_one (by positivity)]
    linarith [le_abs_self c]
  have hp := hint t₀ (hct t₀ (abs_of_pos ht₀pos))
  have hn := hint (-t₀) (hct (-t₀) (by rw [abs_neg, abs_of_pos ht₀pos]))
  have hid : Integrable id (π.bind κ) := by
    refine Integrable.mono' (((integrable_const |mu|).add ((hp.add hn).div_const t₀)))
      measurable_id.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    simp only [id, Real.norm_eq_abs, Pi.add_apply]
    have h1 : |t₀ * (x - mu)| ≤ Real.exp (t₀ * (x - mu)) + Real.exp (-t₀ * (x - mu)) := by
      have a1 := Real.add_one_le_exp (t₀ * (x - mu))
      have a2 := Real.add_one_le_exp (-t₀ * (x - mu))
      rcases abs_cases (t₀ * (x - mu)) with ⟨h, -⟩ | ⟨h, -⟩ <;>
        nlinarith [Real.exp_pos (t₀ * (x - mu)), Real.exp_pos (-t₀ * (x - mu))]
    rw [abs_mul, abs_of_pos ht₀pos] at h1
    have h2 : |x - mu| ≤ (Real.exp (t₀ * (x - mu)) + Real.exp (-t₀ * (x - mu))) / t₀ := by
      rw [le_div_iff₀ ht₀pos]; linarith
    have h3 : |x| ≤ |mu| + |x - mu| := by
      have := abs_add_le mu (x - mu); simp only [add_sub_cancel] at this; linarith
    linarith
  have hmeanν : ∫ x, id x ∂(π.bind κ) = mu := by
    have h := hid
    rw [Measure.comp_eq_comp_const_apply] at h ⊢
    rw [ProbabilityTheory.Kernel.integral_comp h]
    simp [ProbabilityTheory.Kernel.const_apply, hmean]
  refine ⟨inferInstance, hid, fun t ht => ?_⟩
  simp only [id] at hmeanν ⊢
  rw [hmeanν]
  refine ⟨hint t ht, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (Real.exp_pos _).le)
    (by fun_prop)]
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (hlb t ht)
