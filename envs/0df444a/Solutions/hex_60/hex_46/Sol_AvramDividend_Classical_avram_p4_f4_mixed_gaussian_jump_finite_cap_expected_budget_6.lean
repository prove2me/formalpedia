-- Prove2me | solution 6 for AvramDividend.Classical.avram_p4_f4_mixed_gaussian_jump_finite_cap_expected_budget
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-19T00:19:03.937615+00:00
-- url     : https://prove2.me/submissions/864b0bb6-a0a5-4c39-bfe0-8b11c645fd1e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_01.hex_17.Thm_AvramDividend_Classical_avram_p4_f5_original_finite_cap_natural_terminal_L1
import Theorems.hex_87.hex_b3.Thm_AvramDividend_Classical_avram_ubv_mixed12_finite_activity_positive_clock
import Theorems.hex_26.hex_bf.Thm_AvramDividend_Classical_avram_mix_inf20_original_same_source_expected_positive_budget_B
import Theorems.hex_a2.hex_62.Thm_AvramDividend_Classical_avram_ubv_hor3_original_zero_clock_term_cash_pathwise_le
import Theorems.hex_1c.hex_02.Thm_AvramDividend_Classical_avram_p4_f12_stopped_nonnegative_clock_zero_event_measurable
import Theorems.hex_4e.hex_4d.Thm_AvramDividend_Classical_avram_ubv_finite9_turn10_clock_partition_mean_upper

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal

noncomputable section

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (hν : X.ν ≠ 0) (hσ : X.σ ≠ 0) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω))
    (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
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
    (hTermMeas : AEStronglyMeasurable Term P)
    (hCashI : Integrable Cash P)
    (hFinite : C ≠ ⊤) :
    (∫ ω, Term ω + Cash ω ∂P) ≤ w x := by
  letI : IsProbabilityMeasure P := X.isProbability
  have hTermI : Integrable Term P :=
    AvramDividend.Classical.avram_p4_f5_original_finite_cap_natural_terminal_L1
      X hX hBV hν hσ q hq w C hC hw0 hw_cont hw_neg
      hw_smooth hw_gen hw_grad x hx hxc D hD hw_nonneg
      hjump n hn τ hτeq hτmeas hτstop W Cash Term hW hCash hTerm
      hTermMeas hCashI hFinite
  have hRewardI : Integrable (fun ω => Term ω + Cash ω) P :=
    hTermI.add hCashI
  let s : ℕ → Ω → ℝ≥0 := fun _ => τ
  let F : ℕ → Ω → ℝ := fun _ ω => Term ω + Cash ω
  have hsStop : ∀ k, IsStoppingTime 𝓕.rightCont
      (fun ω => (s k ω : WithTop ℝ≥0)) := by
    intro k
    exact hτstop
  have hsLe : ∀ k ω, s k ω ≤ τ ω := by
    intro k ω
    exact le_rfl
  have hFs : ∀ k ω, F k ω =
      Real.exp (-(q * (s k ω : ℝ))) *
        w (if s k ω = 0 ∨ (s k ω : ℝ≥0∞) < ruinTime X x D ω
          then x + X.X (s k ω) ω - rightLimit D (s k ω) ω
          else riskProcess X x D (s k ω) ω) +
      (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (s k ω : ℝ),
        ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal := by
    intro k ω
    dsimp [F, s]
    rw [hTerm ω, hW ω, hCash ω]
  have hFI : ∀ k, Integrable (F k) P := by
    intro k
    exact hRewardI
  have hPos : (∫ ω in {ω : Ω | τ ω ≠ 0},
        (Term ω + Cash ω) ∂P) ≤
      w x * (P {ω : Ω | τ ω ≠ 0}).toReal := by
    by_cases hInf : X.ν (Iio (0 : ℝ)) = ⊤
    · have h := AvramDividend.Classical.avram_mix_inf20_original_same_source_expected_positive_budget_B
        X hX hBV hν hσ q hq w C hC hw0 hw_cont hw_neg
        hw_smooth hw_gen hw_grad x hx hxc D hD hw_nonneg
        hjump n hn τ hτeq hτstop s F hsStop hsLe hFs hFI hInf
      simpa [s, F] using h 0
    · have h := AvramDividend.Classical.avram_ubv_mixed12_finite_activity_positive_clock
        X hX hBV hν hσ q hq w C hC hw0 hw_cont hw_neg
        hw_smooth hw_gen hw_grad x hx hxc D hD hw_nonneg
        hjump n hn τ hτeq hτmeas hτstop W Cash Term hW hCash hTerm
        hTermMeas hCashI s F hsStop hsLe hFs hFI hInf
      simpa [s, F] using h 0
  have hZeroMeas : MeasurableSet {ω : Ω | τ ω = 0} :=
    AvramDividend.Classical.avram_p4_f12_stopped_nonnegative_clock_zero_event_measurable
      𝓕 τ hτstop
  have hZero : ∀ ω, τ ω = 0 → Term ω + Cash ω ≤ w x := by
    intro ω hz
    exact AvramDividend.Classical.avram_ubv_hor3_original_zero_clock_term_cash_pathwise_le
      X x q w C D hD hjump τ W Cash Term hW hCash hTerm ω hz
  exact AvramDividend.Classical.avram_ubv_finite9_turn10_clock_partition_mean_upper
    (w x) τ (fun ω => Term ω + Cash ω) hZeroMeas hRewardI hZero hPos
