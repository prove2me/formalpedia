-- Prove2me | solution 1 for AvramDividend.Classical.avram_bva25_original_infinite_jump_cash_compensation_majorant
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-12T07:54:03.579795+00:00
-- url     : https://prove2.me/submissions/856862f4-3fe7-45b6-be8c-7621d3a3b96b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Probability.Process.Filtration
import Theorems.hex_14.hex_5c.Thm_AvramDividend_Classical_avram_bva26_original_infinite_activity_initial_condexp_cash_budget
import Theorems.hex_26.hex_01.Thm_AvramDividend_Classical_avram_mix_fin13_condexp_upper_to_centered_majorant
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open Classical MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw_cont : ContinuousOn w (Ici 0)) (hw0 : 0 ≤ w 0)
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 1 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω))
    (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
        w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (T : ℝ) (hT : 0 < T)
    (hInfinite : ¬ X.ν (Iio (0 : ℝ)) < ⊤) :
    let δ : ℕ → ℝ := fun n => T / ((n : ℝ) + 2)
    let S : ℝ≥0 := ⟨T, le_of_lt hT⟩
    let F : ℕ → Ω → ℝ := fun n ω =>
      (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iio (T - δ n),
        ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal +
      (if (S : ℝ≥0∞) < ruinTime X x D ω then
        Real.exp (-(q * T)) * w (riskProcess X x D S ω) else 0)
    ∀ n : ℕ, ∃ M : Ω → ℝ,
      Integrable (F n) P ∧ Integrable M P ∧
      (∫ ω, M ω ∂P) ≤ 0 ∧
      (∀ᵐ ω ∂P, F n ω ≤ w x + M ω) := by
  letI : IsProbabilityMeasure P := X.isProbability
  intro δ S F n
  have hSource :=
    AvramDividend.Classical.avram_bva26_original_infinite_activity_initial_condexp_cash_budget
      X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth hw_gen hw_grad
      x hx hxc D hD hw_nonneg hjump T hT hInfinite
  obtain ⟨hFin, hUpper⟩ := hSource n
  obtain ⟨M, hM, hCE, hPath⟩ :=
    avram_mix_fin13_condexp_upper_to_centered_majorant
      (𝓕.rightCont 0) (𝓕.rightCont.le 0) (F n) hFin (w x) hUpper
  have hMean : (∫ ω, M ω ∂P) = 0 := by
    calc
      (∫ ω, M ω ∂P) =
          ∫ ω, condExp (𝓕.rightCont 0) P M ω ∂P :=
        (integral_condExp (𝓕.rightCont.le 0)).symm
      _ = ∫ ω, (0 : ℝ) ∂P := integral_congr_ae hCE
      _ = 0 := by simp
  exact ⟨M, hFin, hM, le_of_eq hMean, hPath⟩
