-- Prove2me | solution 1 for AvramDividend.Classical.avram_ubv_jump11_original_purejump_initial_eventwise_stopped_reward_budget
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-08T14:10:40.724733+00:00
-- url     : https://prove2.me/submissions/a5dd33a3-13cb-49cc-ae41-fa2ec512d140
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_bc.hex_e6.Thm_AvramDividend_Classical_avram_ubv_finite12_positive_clock_initial_measurable
import Theorems.hex_c5.hex_c2.Thm_AvramDividend_Classical_avram_ubv_loc6_original_exact_localised_F_zero_clock_le_initial
import Theorems.hex_8e.hex_85.Thm_AvramDividend_Classical_avram_ubv_jump11_initial_event_positive_clock_partition
import Theorems.hex_0b.hex_1a.Thm_AvramDividend_Classical_avram_ubv_jump12_original_positive_clock_eventwise_reward_budget
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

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
    ∀ k (A : Set Ω), MeasurableSet[𝓕.rightCont 0] A →
      (∫ ω in A, F k ω ∂P) ≤ w x * (P A).toReal := by
  classical
  letI : IsProbabilityMeasure P := X.isProbability
  intro k A hA
  let Z : Set Ω := {ω | σ k ω = 0}
  have hPosMeas : MeasurableSet[𝓕.rightCont 0]
      {ω : Ω | σ k ω ≠ 0} :=
    AvramDividend.Classical.avram_ubv_finite12_positive_clock_initial_measurable
      (σ k) (hσstop k)
  have hZ : MeasurableSet[𝓕.rightCont 0] Z := by
    change MeasurableSet[𝓕.rightCont 0] {ω : Ω | σ k ω = 0}
    have heq : {ω : Ω | σ k ω = 0} =
        {ω : Ω | σ k ω ≠ 0}ᶜ := by
      ext ω
      simp
    rw [heq]
    exact hPosMeas.compl
  have hZero : ∀ ω ∈ Z, F k ω ≤ w x := by
    intro ω hω
    exact AvramDividend.Classical.avram_ubv_loc6_original_exact_localised_F_zero_clock_le_initial
      X x q w C D hD hjump (σ k) (F k) (hFsource k) ω hω
  have hPositive : ∀ B : Set Ω,
      MeasurableSet[𝓕.rightCont 0] B →
      (∫ ω in B ∩ Zᶜ, F k ω ∂P) ≤
        w x * (P (B ∩ Zᶜ)).toReal := by
    intro B hB
    simpa only [Z, Set.compl_setOf] using
      (AvramDividend.Classical.avram_ubv_jump12_original_positive_clock_eventwise_reward_budget
        X hX hBV hSigmaZero q hq w C hC hw0 hw_cont
        hw_neg hw_smooth hw_gen hw_grad x hx hxc D hD
        hw_nonneg hjump n hn τ hτeq hτmeas hτstop
        σ F hσstop hσle hFsource hFI k B hB)
  exact AvramDividend.Classical.avram_ubv_jump11_initial_event_positive_clock_partition
    (m := 𝓕.rightCont 0) (hm := 𝓕.rightCont.le 0)
    Z hZ (F k) (hFI k) (w x) hZero hPositive A hA
