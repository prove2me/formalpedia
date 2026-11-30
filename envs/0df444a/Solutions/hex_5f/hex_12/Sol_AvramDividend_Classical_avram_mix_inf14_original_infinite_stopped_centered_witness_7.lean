-- Prove2me | solution 7 for AvramDividend.Classical.avram_mix_inf14_original_infinite_stopped_centered_witness
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-18T23:05:32.756991+00:00
-- url     : https://prove2.me/submissions/bb5c9669-cf60-42e1-8c2d-52d3dcf61f3d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_26.hex_bf.Thm_AvramDividend_Classical_avram_mix_inf20_original_same_source_expected_positive_budget_B
import Theorems.hex_03.hex_12.Thm_AvramDividend_Classical_avram_mix_inf20_positive_clock_supported_centered_of_expected
import Theorems.hex_1c.hex_02.Thm_AvramDividend_Classical_avram_p4_f12_stopped_nonnegative_clock_zero_event_measurable
import Theorems.hex_23.hex_c3.Thm_AvramDividend_Classical_avram_p4_f8_original_exact_clock_zero_reward_le_initial
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (hν : X.ν ≠ 0) (hσ : X.σ ≠ 0)
    (q : ℝ) (hq : 0 < q) (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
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
    (hτstop : IsStoppingTime 𝓕.rightCont (fun ω => (τ ω : WithTop ℝ≥0)))
    (σ : ℕ → Ω → ℝ≥0) (F : ℕ → Ω → ℝ)
    (hσstop : ∀ k, IsStoppingTime 𝓕.rightCont
      (fun ω => (σ k ω : WithTop ℝ≥0)))
    (hσle : ∀ k ω, σ k ω ≤ τ ω)
    (hFsource : ∀ k ω, F k ω =
      Real.exp (-(q * (σ k ω : ℝ))) *
        w (if σ k ω = 0 ∨
              (σ k ω : ℝ≥0∞) < ruinTime X x D ω then
            x + X.X (σ k ω) ω - rightLimit D (σ k ω) ω
          else riskProcess X x D (σ k ω) ω) +
      (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (σ k ω : ℝ),
        ENNReal.ofReal (Real.exp (-(q * s)))
        ∂(dividendMeasure D ω)).toReal)
    (hFI : ∀ k, Integrable (F k) P)
    (hInfiniteActivity : X.ν (Iio (0 : ℝ)) = ⊤) :
    ∀ k, ∃ M : Ω → ℝ,
      Integrable M P ∧ (∫ ω, M ω ∂P) = 0 ∧
      (∀ᵐ ω ∂P, σ k ω = 0 → M ω = 0) ∧
      (∀ᵐ ω ∂P, F k ω ≤ w x + M ω) := by
  letI : IsProbabilityMeasure P := X.isProbability
  have hbudget :=
    avram_mix_inf20_original_same_source_expected_positive_budget_B
      X hX hBV hν hσ q hq w C hC hw0 hw_cont hw_neg
      hw_smooth hw_gen hw_grad x hx hxc D hD hw_nonneg hjump
      n hn τ hτeq hτstop σ F hσstop hσle hFsource hFI
      hInfiniteActivity
  intro k
  have hzero : ∀ ω, σ k ω = 0 → F k ω ≤ w x :=
    avram_p4_f8_original_exact_clock_zero_reward_le_initial
      X x q w C D hD hjump σ F hFsource k
  let A : Set Ω := {ω | σ k ω ≠ 0}
  have hA : MeasurableSet A := by
    exact (avram_p4_f12_stopped_nonnegative_clock_zero_event_measurable
      𝓕 (σ k) (hσstop k)).compl
  have hpositive :
      (∫ ω in A, F k ω ∂P) ≤ w x * (P A).toReal := by
    simpa only [A] using hbudget k
  by_cases hp : 0 < (P A).toReal
  · obtain ⟨M, hMI, hMmean, hOff, hOn⟩ :=
      avram_mix_inf20_positive_clock_supported_centered_of_expected
        A hA (F k) (hFI k) (w x) hp hpositive
    refine ⟨M, hMI, hMmean, ?_, ?_⟩
    · exact Filter.Eventually.of_forall (fun ω hz =>
        hOff ω (by simpa [A, hz]))
    · refine Filter.Eventually.of_forall (fun ω => ?_)
      by_cases hz : σ k ω = 0
      · have hm : M ω = 0 := hOff ω (by simpa [A, hz])
        simpa [hm] using hzero ω hz
      · exact hOn ω (by simpa [A] using hz)
  · have hfinite : P A ≠ ⊤ := (measure_lt_top P A).ne
    have hPAzero : P A = 0 := by
      by_contra hnonzero
      have hr : 0 < (P A).toReal :=
        ENNReal.toReal_pos hnonzero hfinite
      exact (not_lt_of_ge (le_of_not_gt hp)) hr
    have hnull : ∀ᵐ ω ∂P, ω ∉ A := by
      apply ae_iff.mpr
      simpa using hPAzero
    refine ⟨(fun _ => 0), integrable_const (0 : ℝ), ?_, ?_, ?_⟩
    · simp
    · exact Filter.Eventually.of_forall (by intro ω _; rfl)
    · filter_upwards [hnull] with ω hnot
      have hz : σ k ω = 0 := by
        by_contra hne
        exact hnot (by simpa [A] using hne)
      simpa using hzero ω hz
