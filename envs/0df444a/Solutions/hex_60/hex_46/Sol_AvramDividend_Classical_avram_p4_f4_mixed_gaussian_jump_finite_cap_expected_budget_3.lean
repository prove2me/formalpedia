-- Prove2me | solution 3 for AvramDividend.Classical.avram_p4_f4_mixed_gaussian_jump_finite_cap_expected_budget
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-18T13:04:01.540597+00:00
-- url     : https://prove2.me/submissions/279a58da-260a-41fd-a8e5-27fb8b056879
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_01.hex_17.Thm_AvramDividend_Classical_avram_p4_f5_original_finite_cap_natural_terminal_L1
import Theorems.hex_85.hex_fa.Thm_AvramDividend_Classical_avram_p4_f7_original_any_integrable_exact_clock_expected_upper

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
  have hTermI : Integrable Term P :=
    AvramDividend.Classical.avram_p4_f5_original_finite_cap_natural_terminal_L1
      X hX hBV hν hσ q hq w C hC hw0 hw_cont hw_neg
      hw_smooth hw_gen hw_grad x hx hxc D hD hw_nonneg
      hjump n hn τ hτeq hτmeas hτstop W Cash Term hW hCash hTerm
      hTermMeas hCashI hFinite
  have hRewardI : Integrable (fun ω => Term ω + Cash ω) P :=
    hTermI.add hCashI
  let clocks : ℕ → Ω → ℝ≥0 := fun _ => τ
  let rewards : ℕ → Ω → ℝ := fun _ ω => Term ω + Cash ω
  have hClocks : ∀ k, IsStoppingTime 𝓕.rightCont
      (fun ω => (clocks k ω : WithTop ℝ≥0)) := by
    intro k
    exact hτstop
  have hSubordinate : ∀ k ω, clocks k ω ≤ τ ω := by
    intro k ω
    exact le_rfl
  have hExact : ∀ k ω, rewards k ω =
      Real.exp (-(q * (clocks k ω : ℝ))) *
        w (if clocks k ω = 0 ∨
              (clocks k ω : ℝ≥0∞) < ruinTime X x D ω then
            x + X.X (clocks k ω) ω - rightLimit D (clocks k ω) ω
          else riskProcess X x D (clocks k ω) ω) +
        (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (clocks k ω : ℝ),
          ENNReal.ofReal (Real.exp (-(q * s))) ∂(dividendMeasure D ω)).toReal := by
    intro k ω
    dsimp [rewards, clocks]
    rw [hTerm ω, hW ω, hCash ω]
  have hFint : ∀ k, Integrable (rewards k) P := by
    intro k
    exact hRewardI
  have hBudget : ∀ k, (∫ ω, rewards k ω ∂P) ≤ w x :=
    AvramDividend.Classical.avram_p4_f7_original_any_integrable_exact_clock_expected_upper
      X hX hBV q hq w C hC hw0 hw_cont hw_neg
      hw_smooth hw_gen hw_grad x hx hxc D hD hw_nonneg
      hjump n hn τ hτeq hτmeas hτstop W Cash Term hW hCash hTerm
      hTermMeas hCashI clocks rewards hClocks hSubordinate hExact hFint
  simpa only [rewards] using hBudget 0
