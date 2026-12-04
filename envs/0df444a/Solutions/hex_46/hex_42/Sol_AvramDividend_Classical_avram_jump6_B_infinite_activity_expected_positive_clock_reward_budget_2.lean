-- Prove2me | solution 2 for AvramDividend.Classical.avram_jump6_B_infinite_activity_expected_positive_clock_reward_budget
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:39:53.138378+00:00
-- url     : https://prove2.me/submissions/c4904a5b-5e79-4f2c-a6ef-a2ea78ded3fb

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_1e.hex_fa.Thm_AvramDividend_Classical_avram_sweep18_original_UBV_HJB_stopping_criteria
import Theorems.hex_67.hex_56.Thm_AvramDividend_Classical_avram_wave6_06_original_actual_piecewise_discounted_terminal_auto_measurable
import Theorems.hex_ab.hex_44.Thm_AvramDividend_Classical_avram_p4_f5_original_real_stopped_payoff_integrability_and_mean_budget
import Theorems.hex_bc.hex_e6.Thm_AvramDividend_Classical_avram_ubv_finite12_positive_clock_initial_measurable
import Theorems.hex_a7.hex_0a.Thm_AvramDividend_Classical_avram_locmoll_condition_on_initial_event
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (hInfinite : X.ν (Iio (0 : ℝ)) = ⊤) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw_cont : ContinuousOn w (Ici 0)) (hw0 : 0 ≤ w 0)
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_hjb : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧
        max (X.generator w y - q * w y) (1 - deriv w y) = 0)
    (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hxpos : 0 < x)
    (k : ℕ) (hk : 0 < k)
    (τ : Ω → ℝ≥0)
    (hτeq : ∀ ω, τ ω =
      (min (ruinTime X x D ω) (k : ℝ≥0∞)).toNNReal)
    (hτmeas : Measurable (fun ω => (τ ω : ℝ)))
    (hτstop : IsStoppingTime 𝓕.rightCont
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (W Cash Term : Ω → ℝ)
    (hW : ∀ ω, W ω = if τ ω = 0 ∨
      (τ ω : ℝ≥0∞) < ruinTime X x D ω
      then x + X.X (τ ω) ω - rightLimit D (τ ω) ω
      else riskProcess X x D (τ ω) ω)
    (hCash : ∀ ω, Cash ω = (∫⁻ s in
      paymentTimes (ruinTime X x D ω) ∩ Iic (τ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * s)))
        ∂(dividendMeasure D ω)).toReal)
    (hTerm : ∀ ω, Term ω = Real.exp (-(q * (τ ω : ℝ))) * w (W ω))
    (hCashI : Integrable Cash P) :
    MeasurableSet {ω : Ω | τ ω ≠ 0} ∧
    Integrable (fun ω => Term ω + Cash ω) P ∧
    (∫ ω in {η : Ω | τ η ≠ 0}, Term ω + Cash ω ∂P) ≤
      w x * (P {η : Ω | τ η ≠ 0}).toReal := by
  classical
  letI : IsProbabilityMeasure P := X.isProbability
  let A : Set Ω := {ω | τ ω ≠ 0}
  have hA : MeasurableSet[𝓕.rightCont 0] A := avram_ubv_finite12_positive_clock_initial_measurable τ hτstop
  obtain ⟨hg, hd, hp, hj⟩ := avram_sweep18_original_UBV_HJB_stopping_criteria X hBV q w C hC hw_cont hw0 hw_smooth hw_hjb x hx hxc D hD
  have hm := avram_wave6_06_original_actual_piecewise_discounted_terminal_auto_measurable X x C D hD w hw_cont hw_neg q τ hτstop W Term hW hTerm
  have hI := (avram_p4_f5_original_real_stopped_payoff_integrability_and_mean_budget X hX hBV q hq w C hC hw0 hw_cont hw_neg hw_smooth hg hd x hxpos hxc D hD hp hj k hk τ hτeq hτmeas hτstop W Cash Term hW hCash hTerm hm hCashI).1
  refine ⟨(𝓕.rightCont.le 0) _ hA, hI, ?_⟩
  change (∫ ω in A, Term ω + Cash ω ∂P) ≤ w x * (P A).toReal
  by_cases hz : P A = 0
  · simp [Measure.restrict_eq_zero.mpr hz, hz]
  obtain ⟨Y, hpath, hcy, hsy, hny, hy⟩ := avram_locmoll_condition_on_initial_event X hX A hA hz
  have hD' : IsAdmissibleLe Y x C D := by
    simpa only [IsAdmissibleLe, IsAdmissible, ruinTime, riskProcess, hpath] using hD
  have hW' : ∀ ω, W ω = if τ ω = 0 ∨ (τ ω : ℝ≥0∞) < ruinTime Y x D ω then x + Y.X (τ ω) ω - rightLimit D (τ ω) ω else riskProcess Y x D (τ ω) ω := by
    intro ω
    have hr : ruinTime Y x D ω = ruinTime X x D ω := by simp only [ruinTime, riskProcess, hpath]
    split <;> rename_i hbranch
    · rw [hr] at hbranch
      simpa only [if_pos hbranch, hpath] using hW ω
    · rw [hr] at hbranch
      simpa only [if_neg hbranch, riskProcess, hpath] using hW ω
  have hCI : Integrable Cash (ProbabilityTheory.cond P A) := by
    unfold ProbabilityTheory.cond
    apply Integrable.smul_measure
    all_goals first | exact hCashI.restrict | exact ENNReal.inv_ne_top.mpr hz
  have hmy := avram_wave6_06_original_actual_piecewise_discounted_terminal_auto_measurable Y x C D hD' w hw_cont hw_neg q τ hτstop W Term hW' hTerm
  have hb := (avram_p4_f5_original_real_stopped_payoff_integrability_and_mean_budget Y hy (by simpa only [SpectrallyNegativeLevy.BoundedVariation, hsy, hny] using hBV) q hq w C hC hw0 hw_cont hw_neg hw_smooth (by simpa only [SpectrallyNegativeLevy.GeneratorIntegrable, SpectrallyNegativeLevy.generator, hcy, hsy, hny] using hg) hd x hxpos hxc D hD' (by simpa only [ruinTime, riskProcess, hpath] using hp) (by simpa only [ruinTime, riskProcess, hpath] using hj) k hk τ (by simpa only [ruinTime, riskProcess, hpath] using hτeq) hτmeas hτstop W Cash Term hW' (by simpa only [ruinTime, riskProcess, hpath] using hCash) hTerm hmy hCI).2
  simp only [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul] at hb
  have hpos : 0 < (P A).toReal := ENNReal.toReal_pos hz (measure_ne_top P A)
  have h := mul_le_mul_of_nonneg_left hb hpos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_comm (P A).toReal (w x)] at h
