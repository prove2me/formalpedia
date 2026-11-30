-- Prove2me | solution 5 for AvramDividend.Classical.avram_p4_f11_original_ubv_zero_gaussian_masked_mean_budget_only
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-20T16:13:58.985496+00:00
-- url     : https://prove2.me/submissions/49c5b94c-ac0e-43ed-9359-9073f92f9f6a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Theorems.hex_1c.hex_02.Thm_AvramDividend_Classical_avram_p4_f12_stopped_nonnegative_clock_zero_event_measurable
import Theorems.hex_c1.hex_75.Thm_AvramDividend_Classical_avram_f16_original_masked_sigma_payoff_integrable
import Theorems.hex_bc.hex_e6.Thm_AvramDividend_Classical_avram_ubv_finite12_positive_clock_initial_measurable
import Theorems.hex_c2.hex_33.Thm_AvramDividend_Classical_avram_ubv_jump11_original_purejump_condcentered_stopped_source_witness
import Theorems.hex_12.hex_ae.Thm_AvramDividend_Classical_avram_ubv_finite9_turn11_initial_filtration_ae_martingale_budget
import Theorems.hex_4e.hex_4d.Thm_AvramDividend_Classical_avram_ubv_finite9_turn10_clock_partition_mean_upper
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (hSigmaZero : X.σ = 0) (q : ℝ) (hq : 0 < q)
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
    (hFI : ∀ k, Integrable (F k) P) :
    ∀ k, (∫ ω, (if σ k ω = 0 then w x else F k ω) ∂P) ≤ w x := by
  classical
  letI : IsProbabilityMeasure P := X.isProbability
  intro k
  have hzMeas : MeasurableSet {ω : Ω | σ k ω = 0} :=
    AvramDividend.Classical.avram_p4_f12_stopped_nonnegative_clock_zero_event_measurable
      𝓕 (σ k) (hσstop k)
  have hMaskI :
      Integrable (fun ω => if σ k ω = 0 then w x else F k ω) P :=
    AvramDividend.Classical.avram_f16_original_masked_sigma_payoff_integrable
      X hX hBV q hq w C hC hw0 hw_cont hw_neg hw_smooth
      hw_gen hw_grad x hx hxc D hD hw_nonneg hjump
      n hn τ hτeq hτmeas hτstop W Cash Term hW hCash hTerm hTermMeas
      hCashI σ F hσstop hσle hFsource hFI k
  have hpMeas :
      MeasurableSet[𝓕.rightCont 0] {ω : Ω | σ k ω ≠ 0} :=
    AvramDividend.Classical.avram_ubv_finite12_positive_clock_initial_measurable
      (σ k) (hσstop k)
  obtain ⟨M, hMI, hCondZero, hUpper⟩ :=
    AvramDividend.Classical.avram_ubv_jump11_original_purejump_condcentered_stopped_source_witness
      X hX hBV hSigmaZero q hq w C hC hw0 hw_cont hw_neg
      hw_smooth hw_gen hw_grad x hx hxc D hD hw_nonneg hjump
      n hn τ hτeq hτmeas hτstop W Cash Term hW hCash hTerm hTermMeas
      hCashI σ F hσstop hσle hFsource hFI k
  have hpBound :
      (∫ ω in {ω : Ω | σ k ω ≠ 0}, F k ω ∂P) ≤
        w x * (P {ω : Ω | σ k ω ≠ 0}).toReal :=
    AvramDividend.Classical.avram_ubv_finite9_turn11_initial_filtration_ae_martingale_budget
      (𝓕 := 𝓕) (w x) (F k) M (hFI k) hMI hCondZero hUpper
      _ hpMeas
  have hpEq :
      (∫ ω in {ω : Ω | σ k ω ≠ 0},
        (if σ k ω = 0 then w x else F k ω) ∂P) =
        (∫ ω in {ω : Ω | σ k ω ≠ 0}, F k ω ∂P) := by
    apply integral_congr_ae
    have hpMeasP : MeasurableSet {ω : Ω | σ k ω ≠ 0} := by
      change MeasurableSet ({ω : Ω | σ k ω = 0}ᶜ)
      exact hzMeas.compl
    filter_upwards [ae_restrict_mem hpMeasP] with ω hω
    simp [hω]
  apply AvramDividend.Classical.avram_ubv_finite9_turn10_clock_partition_mean_upper
    (w x) (σ k) (fun ω => if σ k ω = 0 then w x else F k ω)
    hzMeas hMaskI
  · intro ω hω
    simp [hω]
  · simpa only [hpEq] using hpBound
