-- Prove2me | solution 2 for AvramDividend.Classical.avram_p4_f4_zero_jump_source_reduction
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-19T22:26:50.039968+00:00
-- url     : https://prove2.me/submissions/1fc9698c-88ec-4f30-8039-b6891ce011b7
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_8e.hex_6d.Thm_AvramDividend_Classical_avram_a19_zerojump_finitecap_five_witness
import Theorems.hex_82.hex_b7.Thm_AvramDividend_Classical_avram_f6_zero_nu_topcap_exact_clock_expected_budget
import Theorems.hex_f0.hex_d9.Thm_AvramDividend_Classical_avram_p4_f7_original_uniform_clock_budget_implies_natural_L1
import Theorems.hex_b7.hex_7e.Thm_AvramDividend_Classical_avram_p4_f_assembly_expected_budget_witness_of_original_L1
open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (hν : X.ν = 0) (q : ℝ) (hq : 0 < q)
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
    (hCashI : Integrable Cash P) :
    ∃ Mc Ms Ml G R : Ω → ℝ,
      Integrable Mc P ∧ Integrable Ms P ∧ Integrable Ml P ∧
      Integrable G P ∧
      (∫ ω, Mc ω ∂P) = 0 ∧
      (∫ ω, Ms ω ∂P) = 0 ∧
      (∫ ω, Ml ω ∂P) = 0 ∧
      (∀ᵐ ω ∂P, G ω ≤ 0) ∧
      (∀ᵐ ω ∂P, R ω ≤ 0) ∧
      (∀ᵐ ω ∂P, Term ω + Cash ω ≤
        w x + Mc ω + Ms ω + Ml ω + G ω + R ω) := by
  by_cases hTop : C = ⊤
  · obtain ⟨hTermI, hBudget⟩ :=
      avram_p4_f7_original_uniform_clock_budget_implies_natural_L1
        X hX hBV q hq w C hC hw0 hw_cont hw_neg hw_smooth hw_gen hw_grad
        x hx hxc D hD hw_nonneg hjump n hn τ hτeq hτmeas hτstop
        W Cash Term hW hCash hTerm hTermMeas hCashI
        (by
          intro σ F hσstop hσle hFsource hFI
          exact avram_f6_zero_nu_topcap_exact_clock_expected_budget
            X hX hBV q hq w C hC hTop hw0 hw_cont hw_neg hw_smooth
            hw_gen hw_grad x hx hxc D hD hw_nonneg hjump n hn τ
            hτeq hτmeas hτstop W Cash Term hW hCash hTerm
            hTermMeas hCashI σ F hσstop hσle hFsource hFI hν)
    obtain ⟨M, G, H, hMI, hGI, hHI, hMzero, hGH, hPayoff⟩ :=
      avram_p4_f_assembly_expected_budget_witness_of_original_L1
        X w x Term Cash hTermI hCashI hBudget
    refine ⟨M, (fun _ => 0), (fun _ => 0),
      (fun ω => G ω + H ω), (fun _ => 0),
      hMI, by simp, by simp, hGI.add hHI, hMzero,
      by simp, by simp, hGH, by simp, ?_⟩
    filter_upwards [hPayoff] with ω hω
    linarith
  · exact avram_a19_zerojump_finitecap_five_witness
      X hX hBV hν q hq w C hC hw0 hw_cont hw_neg hw_smooth hw_gen
      hw_grad x hx hxc D hD hw_nonneg hjump n hn τ hτeq hτmeas
      hτstop W Cash Term hW hCash hTerm hTermMeas hCashI hTop
