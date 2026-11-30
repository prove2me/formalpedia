-- Prove2me | solution 5 for AvramDividend.Classical.avram_pj_reward25_original_finite_cap_initial_event_budget
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-19T20:01:18.074192+00:00
-- url     : https://prove2.me/submissions/5d2539fb-d06b-42f5-9f1c-b4d6981971f6
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_c4.hex_c2.Thm_AvramDividend_Classical_avram_pj_workerC_positive_clock_physical_residual_mean_small
import Theorems.hex_3c.hex_c5.Thm_AvramDividend_Classical_avram_pj_workerC_positiveclock_to_any_event_gap_L1
import Theorems.hex_1c.hex_02.Thm_AvramDividend_Classical_avram_p4_f12_stopped_nonnegative_clock_zero_event_measurable
import Theorems.hex_63.hex_fe.Thm_AvramDividend_Classical_avram_pj_workerC_original_zero_clock_local_gap_eq
import Theorems.hex_f9.hex_39.Thm_AvramDividend_Classical_avram_pj_reward75_original_trueclock_signed_Ito_physical_error_small
import Theorems.hex_ff.hex_6e.Thm_AvramDividend_Classical_avram_pj_reward74_original_trueclock_compensated_JBL_initial_event_upper
import Theorems.hex_af.hex_fb.Thm_AvramDividend_Classical_avram_pj_reward71_original_posresidual_signed_ledger_transfer
import Theorems.hex_18.hex_b8.Thm_AvramDividend_Classical_avram_pj_reward77_tolerance_dependent_compensated_source_eventwise_budget
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing) (hBV : ¬ X.BoundedVariation) (hSigmaZero : X.σ = 0) (q : ℝ) (hq : 0 < q) (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C) (hCfinite : C ≠ ⊤) (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0)) (hw_neg : ∀ y < 0, w y = 0) (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C}) (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0) (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y) (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C) (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D) (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t → (t : ℝ≥0∞) < ruinTime X x D ω → 0 ≤ w (riskProcess X x D t ω)) (hjump : ∀ ω (t : ℝ≥0), (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) → rightLimit D t ω - D t ω ≤ w (riskProcess X x D t ω) - w (riskProcess X x D t ω - (rightLimit D t ω - D t ω))) (n : ℕ) (hn : 0 < n) (τ : Ω → ℝ≥0) (hτeq : ∀ ω, τ ω = (min (ruinTime X x D ω) (n : ℝ≥0∞)).toNNReal) (hτmeas : Measurable (fun ω => (τ ω : ℝ))) (hτstop : IsStoppingTime 𝓕.rightCont (fun ω => (τ ω : WithTop ℝ≥0))) (ρ : Ω → ℝ≥0) (hρstop : IsStoppingTime 𝓕.rightCont (fun ω => (ρ ω : WithTop ℝ≥0))) (hρle : ∀ ω, ρ ω ≤ τ ω) (G : Ω → ℝ) (hGdef : ∀ ω, G ω = (if ρ ω = 0 then w x else Real.exp (-(q * (ρ ω : ℝ))) * w (if (ρ ω : ℝ≥0∞) < ruinTime X x D ω then x + X.X (ρ ω) ω - rightLimit D (ρ ω) ω else riskProcess X x D (ρ ω) ω) + (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (ρ ω : ℝ), ENNReal.ofReal (Real.exp (-(q * s))) ∂(dividendMeasure D ω)).toReal)) (hGI : Integrable G P) (A : Set Ω) (hA : MeasurableSet[𝓕.rightCont 0] A) : (∫ ω in A, G ω ∂P) ≤ w x * (P A).toReal := by
  letI : IsProbabilityMeasure P := X.isProbability
  refine avram_pj_reward77_tolerance_dependent_compensated_source_eventwise_budget
    A G (w x) hGI ?_
  intro ε hε
  obtain ⟨Cband, u, v, δ, η, hu, hδ, hδone, huv, hη,
    hηone, hv, hvCap, hwband, hPos⟩ :=
    avram_pj_workerC_positive_clock_physical_residual_mean_small
      X hX hBV hSigmaZero q hq w C hC hCfinite hw0 hw_cont
      hw_neg hw_smooth hw_gen hw_grad x hx hxc D hD hw_nonneg
      hjump n hn τ hτeq hτmeas hτstop ρ hρstop hρle G hGdef hGI A hA ε hε
  have hCenter :=
    avram_pj_reward74_original_trueclock_compensated_JBL_initial_event_upper
      X hX hBV hSigmaZero q hq w C hC hCfinite hw0 hw_cont
      hw_neg hw_smooth hw_gen hw_grad x hx hxc D hD hw_nonneg
      hjump n hn τ hτeq hτmeas hτstop ρ hρstop hρle G hGdef hGI A hA
      Cband u v δ η hu hδ hδone huv hη hηone hv hvCap hwband
  let T : ℝ≥0 := (n : ℝ≥0)
  let a : (ℝ≥0 × Ω) → ℝ := fun p =>
    if p.1 ≤ T then Real.exp (-(q * (p.1 : ℝ))) else 0
  let Y : ℝ≥0 × Ω → ℝ := fun p => Function.leftLim
    (fun s : ℝ≥0 => x + X.X s p.2 - rightLimit D s p.2) p.1
  let H : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
    (if Y p.1 ∈ Icc (u + δ) v then
      w (Y p.1 + p.2) - w (Y p.1) else 0) -
    (if -1 < p.2 then
      p.2 * (if Y p.1 ∈ Icc (u + δ) v then deriv w (Y p.1) else 0)
      else 0)
  let HS : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
    (if (p.1.1 : ℝ≥0∞) ≤ ruinTime X x D p.1.2 then
      (1 : ℝ) else 0) * H p
  let GW : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p => a p.1 * HS p
  let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
    ((Measure.count.restrict {s : ℝ≥0 | 0 < s ∧ X.X s ω -
      Function.leftLim (fun t : ℝ≥0 => X.X t ω) s ≠ 0}).map (fun s : ℝ≥0 => (s, X.X s ω - Function.leftLim (fun t : ℝ≥0 => X.X t ω) s)))
  let μT : Measure ℝ≥0 :=
    ((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).map Real.toNNReal
  let J : (Ω → ℝ≥0) → Ω → ℝ := fun ρ ω => (∫ p, (if p.1 ≤ ρ ω then GW ((p.1, ω), p.2) else 0) ∂(NX ω)) - (∫ t, ∫ z, (if t ≤ ρ ω then GW ((t, ω), z) else 0) ∂(X.ν.restrict (Iio (0 : ℝ))) ∂μT)
  let R : ℝ≥0 × Ω → ℝ := fun p => Real.exp (-(q * (p.1 : ℝ))) * ((if (p.1 : ℝ≥0∞) ≤ ruinTime X x D p.2 then (1 : ℝ) else 0) * (if Y p ∈ Icc (u + δ) v then
          X.generator w (Y p) - q * w (Y p) else 0))
  let B : (Ω → ℝ≥0) → Ω → ℝ := fun σ ω =>
    ∫ t : ℝ≥0, if t ≤ σ ω then R (t, ω) else 0 ∂μT
  let L : Ω → ℝ := fun ω => (∫ p, (if p.1 ≤ ρ ω ∧ p.2 ∈ Ioo (-1 : ℝ) (-η) then Real.exp (-(q * (p.1 : ℝ))) * (if Y (p.1, ω) ∈ Icc (u + δ) v then
          deriv w (Y (p.1, ω)) * p.2 else 0) else 0) ∂(NX ω)) - (∫ t, ∫ z, (if t ≤ ρ ω ∧ z ∈ Ioo (-1 : ℝ) (-η) then Real.exp (-(q * (t : ℝ))) * (if Y (t, ω) ∈ Icc (u + δ) v then
            deriv w (Y (t, ω)) * z else 0) else 0) ∂(X.ν.restrict (Iio (0 : ℝ))) ∂μT)
  let U : Ω → ℝ := fun ω => w x + (J ρ ω + B ρ ω + L ω)
  let H0 : Ω → ℝ := fun ω => J ρ ω + B ρ ω + L ω
  change (Integrable H0 P ∧ (∫ ω in A, H0 ω ∂P) ≤ 0) at hCenter
  rcases hCenter with ⟨hHI, hMean⟩
  refine ⟨H0, hHI, hMean, ?_⟩
  have hUI : Integrable U P := by
    change Integrable (fun ω => w x + H0 ω) P
    exact (integrable_const _).add hHI
  have hAmeas : MeasurableSet A := by
    exact (𝓕.rightCont.le 0) A hA
  have hSmeas : MeasurableSet {ω : Ω | ρ ω ≠ 0} := by
    have hz := avram_p4_f12_stopped_nonnegative_clock_zero_event_measurable
      𝓕 ρ hρstop
    simpa only [Set.compl_setOf] using hz.compl
  have hOff : ∀ᵐ ω ∂P, ω ∉ {ω : Ω | ρ ω ≠ 0} → G ω = U ω := by
    apply Filter.Eventually.of_forall
    intro ω hz
    have hρ : ρ ω = 0 := by simpa using hz
    have hEq :=
      avram_pj_workerC_original_zero_clock_local_gap_eq
        X hX hBV hSigmaZero q hq w C hC hCfinite hw0
        hw_cont hw_neg hw_smooth hw_gen hw_grad x hx hxc
        D hD hw_nonneg hjump n hn τ hτeq hτmeas hτstop
        ρ hρstop hρle G hGdef hGI A hA u v δ η ω hρ
    simpa only [U] using hEq
  have hSbudget : (∫ ω in {ω : Ω | ρ ω ≠ 0},
      max (0 : ℝ) (G ω - U ω) ∂P) ≤ ε := by
    change (∫ ω in {ω : Ω | ρ ω ≠ 0},
      max (0 : ℝ) (G ω - U ω) ∂P) ≤ ε / 2 at hPos
    linarith
  have hAny := avram_pj_workerC_positiveclock_to_any_event_gap_L1
    A {ω : Ω | ρ ω ≠ 0} hAmeas hSmeas G U
    (hGI.sub hUI) hOff ε hSbudget
  convert hAny using 1
  congr 1
  funext ω
  dsimp only [U, H0]
  ring
