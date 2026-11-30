-- Prove2me | solution 2 for AvramDividend.Classical.avram_jb26_original_positive_clock_eventwise_cash
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-12T22:17:50.183785+00:00
-- url     : https://prove2.me/submissions/5e547036-9707-4a04-bcea-170bf51b8f0f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Probability.Process.Stopping
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Definitions.hex_a1.hex_51.Def_AvramDividend_Classical_TwoSidedExit
import Theorems.hex_55.hex_19.Thm_AvramDividend_Classical_avram_mix_fin36_original_finitecap_any_stopped_full_reward_L1
import Theorems.hex_bc.hex_e6.Thm_AvramDividend_Classical_avram_ubv_finite12_positive_clock_initial_measurable
import Theorems.hex_65.hex_03.Thm_AvramDividend_Classical_avram_b21_initial_event_local_aggregate_budget
import Theorems.hex_4f.hex_2c.Thm_AvramDividend_Classical_avram_b21_original_clipped_cash_local_aggregate_error
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

/-- A true original eventwise stopped Ito-Meyer epsilon certificate implies the original finite mixed reward budget. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing) (hBV : ¬ X.BoundedVariation) (hν : X.ν ≠ 0) (hσ : X.σ ≠ 0) (q : ℝ) (hq : 0 < q) (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C) (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0)) (hw_neg : ∀ y < 0, w y = 0) (hw_smooth : ContDiffOn ℝ 2 w
      {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C}) (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0) (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      1 ≤ deriv w y) (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C) (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D) (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω)) (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω - (rightLimit D t ω - D t ω))) (n : ℕ) (hn : 0 < n) (ρ : Ω → ℝ≥0) (hρstop : IsStoppingTime 𝓕.rightCont
      (fun ω => (ρ ω : WithTop ℝ≥0))) (hρbound : ∀ ω, ρ ω ≤ (n : ℝ≥0)) (hρclip : ∀ ω, ρ ω ≤
      (min (ruinTime X x D ω) (n : ℝ≥0∞)).toNNReal) (hFiniteActivity : X.ν (Iio (0 : ℝ)) ≠ ⊤) (hCfinite : C ≠ ⊤) (κ : ℕ → Ω → ℝ≥0)
    (hκexact : ∀ k ω, κ k ω =
      (min (ρ ω : ℝ≥0∞)
        (twoSidedExitUpTime X ((k : ℝ) + 1) ω)).toNNReal)
    (hκstop : ∀ k, IsStoppingTime 𝓕.rightCont
      (fun ω => (κ k ω : WithTop ℝ≥0)))
    (H : ℕ → Ω → ℝ)
    (hHsource : ∀ k ω, H k ω =
      Real.exp (-(q * (κ k ω : ℝ))) *
        w (if κ k ω = 0 ∨
              (κ k ω : ℝ≥0∞) < ruinTime X x D ω then
            x + X.X (κ k ω) ω - rightLimit D (κ k ω) ω
          else riskProcess X x D (κ k ω) ω) +
      (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (κ k ω : ℝ),
        ENNReal.ofReal (Real.exp (-(q * s)))
        ∂(dividendMeasure D ω)).toReal) :
    ∀ k (A : Set Ω), MeasurableSet[𝓕.rightCont 0] A →
      (∫ ω in A ∩ {η : Ω | κ k η ≠ 0}, H k ω ∂P) ≤
        w x * (P (A ∩ {η : Ω | κ k η ≠ 0})).toReal := by
  classical
  letI : IsProbabilityMeasure P := X.isProbability
  intro k A hA
  let E : Set Ω := A ∩ {η : Ω | κ k η ≠ 0}
  have hE : MeasurableSet[𝓕.rightCont 0] E :=
    hA.inter (avram_ubv_finite12_positive_clock_initial_measurable
      (κ k) (hκstop k))
  have hκbound : ∀ ω, κ k ω ≤ (n : ℝ≥0) := by
    intro ω
    have hmin := ENNReal.toNNReal_mono
      (show (ρ ω : ℝ≥0∞) ≠ ⊤ by simp)
      (min_le_left (ρ ω : ℝ≥0∞)
        (twoSidedExitUpTime X ((k : ℝ) + 1) ω))
    have hmin' :
        (min (ρ ω : ℝ≥0∞)
          (twoSidedExitUpTime X ((k : ℝ) + 1) ω)).toNNReal ≤ ρ ω := by
      simpa using hmin
    rw [hκexact k ω]
    exact hmin'.trans (hρbound ω)
  have hHI : Integrable (H k) P :=
    avram_mix_fin36_original_finitecap_any_stopped_full_reward_L1
      X x q (le_of_lt hq) w hw_cont hw_neg C hCfinite hxc
      D hD n (κ k) (hκstop k) hκbound (H k) (hHsource k)
  have hFIE : IntegrableOn (H k) E P := hHI.integrableOn
  have hEps (ε : ℝ) (hε : 0 < ε) :
      (∫ ω in E, H k ω ∂P) ≤
        w x * (P E).toReal + ε := by
    obtain ⟨M, Err, hMI, hEI, hMzero, hUpper, hErr⟩ :=
      avram_b21_original_clipped_cash_local_aggregate_error
        X hX hBV hν hσ q hq w C hC hw0 hw_cont hw_neg hw_smooth
          hw_gen hw_grad x hx hxc D hD hw_nonneg hjump n hn ρ
          hρstop hρbound hρclip hFiniteActivity hCfinite
          κ hκexact hκstop H hHsource k A hA ε hε
    have hB :=
      avram_b21_initial_event_local_aggregate_budget
        E hE (w x) (H k) M Err hFIE
        (by simpa only [E] using hMI)
        (by simpa only [E] using hEI)
        (by simpa only [E] using hMzero)
        (by simpa only [E] using hUpper)
    have hErr' : (∫ ω in E, Err ω ∂P) ≤ ε := by
      simpa only [E] using hErr
    linarith
  have hFinal : (∫ ω in E, H k ω ∂P) ≤
      w x * (P E).toReal := by
    by_contra hh
    have hGap : 0 < (∫ ω in E, H k ω ∂P) -
        w x * (P E).toReal := by
      have hStrict : w x * (P E).toReal <
          (∫ ω in E, H k ω ∂P) := lt_of_not_ge hh
      linarith
    have hh2 := hEps
      (((∫ ω in E, H k ω ∂P) - w x * (P E).toReal) / 2)
      (by linarith)
    linarith
  simpa only [E] using hFinal
