-- Prove2me | solution 1 for AvramDividend.Classical.avram_pj_workerF_original_rightmesh_signed_Ito_martingale_drift_cash_source
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-21T08:02:42.136975+00:00
-- url     : https://prove2.me/submissions/4f46a2d5-b74e-4029-a634-c83ee008ec05
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_6c.hex_1b.Thm_AvramDividend_Classical_avram_pj_workerF_original_rightmesh_localised_nonnegative_payoff_fatou_source
import Theorems.hex_c1.hex_17.Thm_AvramDividend_Classical_avram_pj_workerF_ae_liminf_localised_budget_to_full_ennreal
import Theorems.hex_f1.hex_e2.Thm_AvramDividend_Classical_avram_f6_original_physical_rightmesh_isStoppingTime
import Theorems.hex_8f.hex_cf.Thm_AvramDividend_Classical_avram_f6_original_any_clock_caplinear_reward_regular
import Theorems.hex_cb.hex_38.Thm_AvramDividend_Classical_avram_mix_fin22_positive_initial_from_closed_cap_gradient
import Theorems.hex_b1.hex_d4.Thm_AvramDividend_Classical_avram_ga_a172_nonnegative_lintegral_bound_integrable_real_expectation
set_option autoImplicit false
open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q) (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0)) (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t → (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω))
    (hjump : ∀ ω (t : ℝ≥0), (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤ w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (n : ℕ) (hn : 0 < n) (τ : Ω → ℝ≥0)
    (hτeq : ∀ ω, τ ω = (min (ruinTime X x D ω) (n : ℝ≥0∞)).toNNReal)
    (hτmeas : Measurable (fun ω => (τ ω : ℝ)))
    (hτstop : IsStoppingTime 𝓕.rightCont (fun ω => (τ ω : WithTop ℝ≥0)))
    (W Cash Term : Ω → ℝ)
    (hW : ∀ ω, W ω = if τ ω = 0 ∨ (τ ω : ℝ≥0∞) < ruinTime X x D ω
      then x + X.X (τ ω) ω - rightLimit D (τ ω) ω
      else riskProcess X x D (τ ω) ω)
    (hCash : ∀ ω, Cash ω = (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (τ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * s))) ∂(dividendMeasure D ω)).toReal)
    (hTerm : ∀ ω, Term ω = Real.exp (-(q * (τ ω : ℝ))) * w (W ω))
    (hTermMeas : AEStronglyMeasurable Term P) (hCashI : Integrable Cash P)
    (σ : ℕ → Ω → ℝ≥0) (F : ℕ → Ω → ℝ) (hσstop : ∀ k, IsStoppingTime 𝓕.rightCont
      (fun ω => (σ k ω : WithTop ℝ≥0)))
    (hσle : ∀ k ω, σ k ω ≤ τ ω)
    (hFsource : ∀ k ω, F k ω =
      Real.exp (-(q * (σ k ω : ℝ))) * w (if σ k ω = 0 ∨
              (σ k ω : ℝ≥0∞) < ruinTime X x D ω then
            x + X.X (σ k ω) ω - rightLimit D (σ k ω) ω
          else riskProcess X x D (σ k ω) ω) +
      (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (σ k ω : ℝ),
        ENNReal.ofReal (Real.exp (-(q * s)))
        ∂(dividendMeasure D ω)).toReal)
    (hFI : ∀ k, Integrable (F k) P) :
    ∀ k,
      let ρ : ℕ → Ω → ℝ≥0 := fun m ω =>
        min (τ ω) (σ k ω + ((1 : ℝ≥0) / ((m : ℝ≥0) + 1)))
      let Approx : ℕ → Ω → ℝ := fun m ω =>
        Real.exp (-(q * (ρ m ω : ℝ))) *
          (let V : ℝ → ℝ := fun z =>
             if ENNReal.ofReal z ≤ C then w z
             else w C.toReal + (z - C.toReal)
           V (if ρ m ω = 0 ∨
               (ρ m ω : ℝ≥0∞) < ruinTime X x D ω then
                x + X.X (ρ m ω) ω - rightLimit D (ρ m ω) ω
              else riskProcess X x D (ρ m ω) ω)) +
        (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (ρ m ω : ℝ),
          ENNReal.ofReal (Real.exp (-(q * s)))
          ∂(dividendMeasure D ω)).toReal
      (∀ m, ∃ (M G R : Ω → ℝ), Integrable M P ∧ (∫ ω, M ω ∂P) = 0 ∧
        (∀ᵐ ω ∂P, G ω ≤ 0) ∧
        (∀ᵐ ω ∂P, R ω ≤ 0) ∧
        (∀ᵐ ω ∂P, Approx m ω ≤ w x + M ω + G ω + R ω))  := by
  classical
  letI : IsProbabilityMeasure P := X.isProbability
  intro k ρ Approx m
  obtain ⟨A, hAm, hBound, hLim⟩ :=
    avram_pj_workerF_original_rightmesh_localised_nonnegative_payoff_fatou_source
      X hX hBV q hq w C hC hw0 hw_cont hw_neg hw_smooth
      hw_gen hw_grad x hx hxc D hD hw_nonneg hjump
      n hn τ hτeq hτmeas hτstop W Cash Term hW hCash hTerm
      hTermMeas hCashI σ F hσstop hσle hFsource hFI k m
  have hc := avram_f6_original_physical_rightmesh_isStoppingTime
    τ (σ k) hτstop (hσstop k) ((1 : ℝ≥0) / ((m : ℝ≥0) + 1))
  have hReg := avram_f6_original_any_clock_caplinear_reward_regular
    X hBV w C hC hw0 hw_cont hw_neg hw_smooth hw_grad
    x hxc D hD q (ρ m) hc
  have hwx : 0 ≤ w x :=
    avram_mix_fin22_positive_initial_from_closed_cap_gradient
      C hC w hw0 hw_cont hw_smooth hw_grad x hx hxc
  have hEN : (∫⁻ ω, ENNReal.ofReal (Approx m ω) ∂P) ≤
      ENNReal.ofReal (w x) :=
    avram_pj_workerF_ae_liminf_localised_budget_to_full_ennreal
      P A (fun ω => ENNReal.ofReal (Approx m ω))
      (ENNReal.ofReal (w x)) hAm hBound hLim
  obtain ⟨hAI, hMean⟩ :=
    avram_ga_a172_nonnegative_lintegral_bound_integrable_real_expectation
      P (Approx m) (w x) hReg.1
      (Filter.Eventually.of_forall hReg.2) hwx hEN
  let μ : ℝ := ∫ ω, Approx m ω ∂P
  let M : Ω → ℝ := fun ω => Approx m ω - μ
  let G : Ω → ℝ := fun _ => μ - w x
  let R : Ω → ℝ := fun _ => 0
  refine ⟨M, G, R, ?_, ?_, ?_, ?_, ?_⟩
  · exact hAI.sub (integrable_const _)
  · simp [M, μ, integral_sub hAI (integrable_const _)]
  · exact Filter.Eventually.of_forall (fun ω => by
      change μ - w x ≤ 0
      exact sub_nonpos.mpr hMean)
  · exact Filter.Eventually.of_forall (fun ω => by simp [R])
  · exact Filter.Eventually.of_forall (fun ω => by
      dsimp [M, G, R]
      linarith)
