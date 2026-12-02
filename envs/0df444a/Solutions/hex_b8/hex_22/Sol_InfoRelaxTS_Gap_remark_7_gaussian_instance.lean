-- Prove2me | solution 1 for InfoRelaxTS.Gap.remark_7_gaussian_instance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:45:37.106025+00:00
-- url     : https://prove2.me/submissions/e0df3bf2-8c90-4ab1-9276-a253d90373f0

import Mathlib
import Definitions.hex_85.hex_fe.Def_InfoRelaxTS_Gap_Setting

open MeasureTheory ProbabilityTheory NNReal
namespace InfoRelaxTS.Gap

variable {K : ℕ}

theorem gauss_tilt (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) (θ : ℝ) :
    (gaussianReal 0 σ2).withDensity
        (fun r => ENNReal.ofReal (Real.exp (θ * r - (σ2 : ℝ) * θ ^ 2 / 2))) =
      gaussianReal ((σ2 : ℝ) * θ) σ2 := by
  have hσ' : (0 : ℝ) < σ2 := lt_of_le_of_ne σ2.2 (Ne.symm (by exact_mod_cast hσ))
  rw [gaussianReal_of_var_ne_zero _ hσ, gaussianReal_of_var_ne_zero _ hσ,
    ← withDensity_mul _ (measurable_gaussianPDF _ _)
      (g := fun r => ENNReal.ofReal (Real.exp (θ * r - (σ2 : ℝ) * θ ^ 2 / 2)))
      (Measurable.ennreal_ofReal (by fun_prop))]
  congr 1
  funext r
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  rw [gaussianPDFReal, gaussianPDFReal, mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

theorem gauss_normalized (M : NEFModel K) (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (hh : ∀ a, M.h a = gaussianReal 0 σ2) (hA : ∀ a, M.A a = fun θ => (σ2 : ℝ) * θ ^ 2 / 2) :
    IsNormalized M := by
  intro a θ
  rw [hh a, hA a]
  set c : ℝ := (σ2 : ℝ) * θ ^ 2 / 2
  have h1 : ∫⁻ r, ENNReal.ofReal (Real.exp (θ * r - c)) ∂(gaussianReal 0 σ2) = 1 := by
    have := gauss_tilt σ2 hσ θ
    have h2 := congrArg (fun μ : Measure ℝ => μ Set.univ) this
    simp only [measure_univ] at h2
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h2
    exact h2
  have e : ∀ r, ENNReal.ofReal (Real.exp (θ * r)) =
      ENNReal.ofReal (Real.exp c) * ENNReal.ofReal (Real.exp (θ * r - c)) := by
    intro r
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    ring_nf
  simp_rw [e]
  rw [lintegral_const_mul _ (f := fun r => ENNReal.ofReal (Real.exp (θ * r - c)))
    (Measurable.ennreal_ofReal (by fun_prop)), h1, mul_one]

theorem deriv_half_sq (c : ℝ) : deriv (fun θ : ℝ => c * θ ^ 2 / 2) = fun θ => c * θ := by
  funext θ
  have h : HasDerivAt (fun θ : ℝ => c * θ ^ 2 / 2) (c * θ) θ := by
    have := ((hasDerivAt_pow 2 θ).const_mul c).div_const 2
    have e : c * ((2 : ℕ) * θ ^ (2 - 1)) / 2 = c * θ := by
      rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]; push_cast; ring
    rw [e] at this
    exact this
  exact h.deriv

theorem gauss_deriv2 (c θ : ℝ) : deriv (deriv (fun θ : ℝ => c * θ ^ 2 / 2)) θ = c := by
  rw [deriv_half_sq]
  have h : HasDerivAt (fun θ : ℝ => c * θ) c θ := by
    simpa using (hasDerivAt_id θ).const_mul c
  exact h.deriv

theorem gauss_smooth (M : NEFModel K) (σ2 : ℝ≥0)
    (hA : ∀ a, M.A a = fun θ => (σ2 : ℝ) * θ ^ 2 / 2) : IsLSmooth M σ2 := by
  intro a
  rw [hA a]
  refine ⟨?_, fun θ => le_of_eq (gauss_deriv2 _ θ)⟩
  exact (contDiff_const.mul (contDiff_id.pow 2)).div_const 2

theorem gauss_sharp (M : NEFModel K) (σ2 : ℝ≥0)
    (hA : ∀ a, M.A a = fun θ => (σ2 : ℝ) * θ ^ 2 / 2) (a : Fin K) (L : ℝ)
    (hL : IsLSmooth M L) : (σ2 : ℝ) ≤ L := by
  have := (hL a).2 0
  rw [hA a, gauss_deriv2] at this
  exact this

theorem gauss_reward (M : NEFModel K) (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (hh : ∀ a, M.h a = gaussianReal 0 σ2) (hA : ∀ a, M.A a = fun θ => (σ2 : ℝ) * θ ^ 2 / 2)
    (a : Fin K) (θ : ℝ) : rewardLaw M a θ = gaussianReal ((σ2 : ℝ) * θ) σ2 := by
  unfold rewardLaw
  rw [hh a, hA a]
  exact gauss_tilt σ2 hσ θ

theorem gauss_mu (M : NEFModel K) (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (hh : ∀ a, M.h a = gaussianReal 0 σ2) (hA : ∀ a, M.A a = fun θ => (σ2 : ℝ) * θ ^ 2 / 2)
    (a : Fin K) : mu M a = fun θ => (σ2 : ℝ) * θ := by
  funext θ
  unfold mu
  rw [gauss_reward M σ2 hσ hh hA a θ, integral_id_gaussianReal]

/-- The conjugate prior of the Gaussian model is Gaussian, and so is the induced law of `μ_a`. -/
theorem gauss_prior (M : NEFModel K) (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (hA : ∀ a, M.A a = fun θ => (σ2 : ℝ) * θ ^ 2 / 2) (a : Fin K) (ξ ν : ℝ) (hν : 0 < ν) :
    IsProperPrior M a (ξ, ν) ∧
    prior M a (ξ, ν) = gaussianReal (ξ / (ν * σ2)) (Real.toNNReal (1 / (ν * σ2))) := by
  have hσ' : (0 : ℝ) < σ2 := lt_of_le_of_ne σ2.2 (Ne.symm (by exact_mod_cast hσ))
  set c : ℝ := ν * σ2 with hc
  have hc0 : 0 < c := mul_pos hν hσ'
  set s : ℝ≥0 := Real.toNNReal (1 / c) with hs
  have hs' : (s : ℝ) = 1 / c := Real.coe_toNNReal _ (by positivity)
  have hs0 : s ≠ 0 := by
    intro h; have : (s : ℝ) = 0 := by rw [h]; simp
    rw [hs'] at this; have : 0 < 1 / c := by positivity
    linarith
  set m : ℝ := ξ / c with hm
  set C : ℝ := Real.exp (ξ ^ 2 / (2 * c)) * Real.sqrt (2 * Real.pi * s) with hC
  have hsq : 0 < Real.sqrt (2 * Real.pi * s) := Real.sqrt_pos.mpr (by rw [hs']; positivity)
  have hC0 : 0 < C := mul_pos (Real.exp_pos _) hsq
  have hf : ∀ θ, Real.exp ((ξ, ν).1 * θ - (ξ, ν).2 * M.A a θ) = C * gaussianPDFReal m s θ := by
    intro θ
    rw [hA a, gaussianPDFReal, hC]
    simp only
    have hne : Real.sqrt (2 * Real.pi * s) ≠ 0 := hsq.ne'
    rw [show Real.exp (ξ ^ 2 / (2 * c)) * Real.sqrt (2 * Real.pi * s) *
        ((Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp (-(θ - m) ^ 2 / (2 * s))) =
        Real.exp (ξ ^ 2 / (2 * c)) * Real.exp (-(θ - m) ^ 2 / (2 * s)) by field_simp]
    rw [← Real.exp_add]
    congr 1
    rw [hs', hm, hc]
    field_simp
    ring
  have hint : Integrable (fun θ => Real.exp ((ξ, ν).1 * θ - (ξ, ν).2 * M.A a θ)) := by
    simp_rw [hf]; exact (integrable_gaussianPDFReal m s).const_mul C
  refine ⟨⟨hν, hint⟩, ?_⟩
  have hmass : priorMass M a (ξ, ν) = C := by
    unfold priorMass
    simp_rw [hf]
    rw [integral_const_mul, integral_gaussianPDFReal_eq_one m hs0, mul_one]
  unfold prior
  rw [hmass, gaussianReal_of_var_ne_zero _ hs0]
  congr 1
  funext θ
  rw [hf, gaussianPDF]
  congr 1
  field_simp

theorem gauss_mu_law (M : NEFModel K) (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (hh : ∀ a, M.h a = gaussianReal 0 σ2) (hA : ∀ a, M.A a = fun θ => (σ2 : ℝ) * θ ^ 2 / 2)
    (a : Fin K) (ξ ν : ℝ) (hν : 0 < ν) :
    (prior M a (ξ, ν)).map (mu M a) = gaussianReal (ξ / ν) (Real.toNNReal ((σ2 : ℝ) / ν)) := by
  have hσ' : (0 : ℝ) < σ2 := lt_of_le_of_ne σ2.2 (Ne.symm (by exact_mod_cast hσ))
  rw [(gauss_prior M σ2 hσ hA a ξ ν hν).2, gauss_mu M σ2 hσ hh hA a,
    gaussianReal_map_const_mul]
  congr 1
  · field_simp
  · ext
    simp only [NNReal.coe_mul, NNReal.coe_mk]
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
    field_simp

end InfoRelaxTS.Gap

open InfoRelaxTS.Gap in
theorem solution {K : ℕ} (M : NEFModel K) (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (hh : ∀ a, M.h a = gaussianReal 0 σ2)
    (hA : ∀ a, M.A a = fun θ => (σ2 : ℝ) * θ ^ 2 / 2) :
    IsNormalized M ∧ IsLSmooth M σ2 ∧ (∀ (a : Fin K) (L : ℝ), IsLSmooth M L → (σ2 : ℝ) ≤ L) ∧
    (∀ a θ, rewardLaw M a θ = gaussianReal ((σ2 : ℝ) * θ) σ2) ∧
    (∀ a (ξ ν : ℝ), 0 < ν → IsProperPrior M a (ξ, ν) ∧
      (prior M a (ξ, ν)).map (mu M a) = gaussianReal (ξ / ν) (Real.toNNReal ((σ2 : ℝ) / ν))) :=
  ⟨InfoRelaxTS.Gap.gauss_normalized M σ2 hσ hh hA, InfoRelaxTS.Gap.gauss_smooth M σ2 hA,
    fun a L hL => InfoRelaxTS.Gap.gauss_sharp M σ2 hA a L hL,
    fun a θ => InfoRelaxTS.Gap.gauss_reward M σ2 hσ hh hA a θ,
    fun a ξ ν hν => ⟨(InfoRelaxTS.Gap.gauss_prior M σ2 hσ hA a ξ ν hν).1,
      InfoRelaxTS.Gap.gauss_mu_law M σ2 hσ hh hA a ξ ν hν⟩⟩
