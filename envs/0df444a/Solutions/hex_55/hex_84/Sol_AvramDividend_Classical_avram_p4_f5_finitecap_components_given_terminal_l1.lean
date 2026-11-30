-- Prove2me | solution 1 for AvramDividend.Classical.avram_p4_f5_finitecap_components_given_terminal_l1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-18T15:05:18.233323+00:00
-- url     : https://prove2.me/submissions/aa57a181-1bc1-43ea-ba3d-a381d42020f7
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_6e.hex_72.Thm_AvramDividend_Classical_avram_ubv_mixed12_original_positive_clock_expected_upper
import Theorems.hex_c5.hex_d7.Thm_AvramDividend_Classical_avram_ubv_gaussian11_conditional_budget_zero_clock_centering
import Theorems.hex_1c.hex_02.Thm_AvramDividend_Classical_avram_p4_f12_stopped_nonnegative_clock_zero_event_measurable
import Theorems.hex_a2.hex_62.Thm_AvramDividend_Classical_avram_ubv_hor3_original_zero_clock_term_cash_pathwise_le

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
    (hTermI : Integrable Term P)
    (hFinite : C ≠ ⊤) :
    ∃ Mc Ms Ml G R : Ω → ℝ,
      Integrable Mc P ∧ Integrable Ms P ∧ Integrable Ml P ∧
      Integrable G P ∧ Integrable R P ∧
      (∫ ω, Mc ω ∂P) = 0 ∧
      (∫ ω, Ms ω ∂P) = 0 ∧
      (∫ ω, Ml ω ∂P) = 0 ∧
      (∀ᵐ ω ∂P, τ ω = 0 →
        Mc ω = 0 ∧ Ms ω = 0 ∧ Ml ω = 0) ∧
      (∀ᵐ ω ∂P, G ω ≤ 0) ∧
      (∀ᵐ ω ∂P, R ω ≤ 0) ∧
      (∀ᵐ ω ∂P, Term ω + Cash ω ≤
        w x + Mc ω + Ms ω + Ml ω + G ω + R ω) := by
  classical
  letI : IsProbabilityMeasure P := X.isProbability
  let A : Set Ω := {ω | τ ω ≠ 0}
  have hA : MeasurableSet A := by
    simpa [A, Set.compl_setOf] using
      (AvramDividend.Classical.avram_p4_f12_stopped_nonnegative_clock_zero_event_measurable
        𝓕 τ hτstop).compl
  have hFI : Integrable (fun ω => Term ω + Cash ω) P := hTermI.add hCashI
  have hPositive : (∫ ω in A, Term ω + Cash ω ∂P) ≤ w x * (P A).toReal := by
    have hp := (AvramDividend.Classical.avram_ubv_mixed12_original_positive_clock_expected_upper
      X hX hBV hν hσ q hq w C hC hw0 hw_cont hw_neg
      hw_smooth hw_gen hw_grad x hx hxc D hD hw_nonneg
      hjump n hn τ hτeq hτmeas hτstop W Cash Term hW hCash hTerm
      hTermMeas hCashI (fun _ => τ) (fun _ ω => Term ω + Cash ω)
      (by intro k; exact hτstop) (by intro k ω; exact le_rfl)
      (by intro k ω; simp only [hTerm ω, hW ω, hCash ω])
      (by intro k; exact hFI)) 0
    simpa [A] using hp
  have hZero : ∀ ω, τ ω = 0 → Term ω + Cash ω ≤ w x :=
    fun ω hz => AvramDividend.Classical.avram_ubv_hor3_original_zero_clock_term_cash_pathwise_le
      X x q w C D hD hjump τ W Cash Term hW hCash hTerm ω hz
  have hWitness : ∃ M : Ω → ℝ,
      Integrable M P ∧ (∫ ω, M ω ∂P) = 0 ∧
      (∀ ω, τ ω = 0 → M ω = 0) ∧
      (∀ᵐ ω ∂P, Term ω + Cash ω ≤ w x + M ω) := by
    by_cases hp : (P A).toReal = 0
    · have hPAzero : P A = 0 := by
        rcases (ENNReal.toReal_eq_zero_iff (P A)).mp hp with hz | ht
        · exact hz
        · exact False.elim (ne_of_lt (measure_lt_top P A) ht)
      have hAE : ∀ᵐ ω ∂P, ω ∉ A := by
        simpa [MeasureTheory.ae_iff] using hPAzero
      refine ⟨fun _ => 0, integrable_const _, by simp, by simp, ?_⟩
      filter_upwards [hAE] with ω hω
      have hτzero : τ ω = 0 := by simpa [A] using hω
      simpa using hZero ω hτzero
    · have hApos : 0 < (P A).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)
      obtain ⟨M, hMI, hMean, hOff, hOn⟩ :=
        AvramDividend.Classical.avram_ubv_gaussian11_conditional_budget_zero_clock_centering
          A hA hApos (fun ω => Term ω + Cash ω) hFI (w x) hPositive
      refine ⟨M, hMI, hMean, (fun ω hz => hOff ω (by simp [A, hz])), ?_⟩
      exact Filter.Eventually.of_forall (fun ω => by
        by_cases hz : τ ω = 0
        · simpa [hOff ω (by simp [A, hz])] using hZero ω hz
        · exact hOn ω (by simp [A, hz]))
  obtain ⟨M, hMI, hMean, hZeroM, hPayoff⟩ := hWitness
  refine ⟨M, (fun _ => 0), (fun _ => 0), (fun _ => 0), (fun _ => 0),
    hMI, integrable_const _, integrable_const _, integrable_const _,
    integrable_const _, hMean, by simp, by simp, ?_, by simp, by simp, ?_⟩
  · exact Filter.Eventually.of_forall (fun ω hz => ⟨hZeroM ω hz, rfl, rfl⟩)
  · simpa only [add_zero] using hPayoff
