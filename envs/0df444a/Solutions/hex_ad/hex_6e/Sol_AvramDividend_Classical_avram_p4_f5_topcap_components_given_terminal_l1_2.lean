-- Prove2me | solution 2 for AvramDividend.Classical.avram_p4_f5_topcap_components_given_terminal_l1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-18T17:42:15.033844+00:00
-- url     : https://prove2.me/submissions/f78b97d6-463b-441a-9681-6f00a13c9e42
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_cd.hex_a1.Thm_AvramDividend_Classical_avram_jump6_E_topcap_original_positive_clock_expected_upper
import Theorems.hex_1c.hex_02.Thm_AvramDividend_Classical_avram_p4_f12_stopped_nonnegative_clock_zero_event_measurable
import Theorems.hex_c5.hex_c2.Thm_AvramDividend_Classical_avram_ubv_loc6_original_exact_localised_F_zero_clock_le_initial
import Theorems.hex_c5.hex_d7.Thm_AvramDividend_Classical_avram_ubv_gaussian11_conditional_budget_zero_clock_centering
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
(X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
(hBV : ¬ X.BoundedVariation) (hν : X.ν ≠ 0) (hσ : X.σ ≠ 0) (q : ℝ) (hq : 0 < q)
(w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C) (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0))
(hw_neg : ∀ y < 0, w y = 0)
(hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
(hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
(hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
(x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
(D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D) (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
(t : ℝ≥0∞) < ruinTime X x D ω → 0 ≤ w (riskProcess X x D t ω)) (hjump : ∀ ω (t : ℝ≥0),
(t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) → rightLimit D t ω - D t ω ≤ w (riskProcess X x D t ω) -
w (riskProcess X x D t ω - (rightLimit D t ω - D t ω))) (n : ℕ) (hn : 0 < n) (τ : Ω → ℝ≥0)
(hτeq : ∀ ω, τ ω = (min (ruinTime X x D ω) (n : ℝ≥0∞)).toNNReal)
(hτmeas : Measurable (fun ω => (τ ω : ℝ)))
(hτstop : IsStoppingTime 𝓕.rightCont (fun ω => (τ ω : WithTop ℝ≥0))) (W Cash Term : Ω → ℝ)
(hW : ∀ ω, W ω = if τ ω = 0 ∨ (τ ω : ℝ≥0∞) < ruinTime X x D ω
then x + X.X (τ ω) ω - rightLimit D (τ ω) ω else riskProcess X x D (τ ω) ω)
(hCash : ∀ ω, Cash ω = (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (τ ω : ℝ),
ENNReal.ofReal (Real.exp (-(q * s))) ∂(dividendMeasure D ω)).toReal)
(hTerm : ∀ ω, Term ω = Real.exp (-(q * (τ ω : ℝ))) * w (W ω))
(hTermMeas : AEStronglyMeasurable Term P) (hCashI : Integrable Cash P)
(hTermI : Integrable Term P) (hTop : C = ⊤) : ∃ Mc Ms Ml G R : Ω → ℝ,
Integrable Mc P ∧ Integrable Ms P ∧ Integrable Ml P ∧ Integrable G P ∧ Integrable R P ∧
(∫ ω, Mc ω ∂P) = 0 ∧ (∫ ω, Ms ω ∂P) = 0 ∧ (∫ ω, Ml ω ∂P) = 0 ∧ (∀ᵐ ω ∂P, τ ω = 0 →
Mc ω = 0 ∧ Ms ω = 0 ∧ Ml ω = 0) ∧ (∀ᵐ ω ∂P, G ω ≤ 0) ∧ (∀ᵐ ω ∂P, R ω ≤ 0) ∧
(∀ᵐ ω ∂P, Term ω + Cash ω ≤ w x + Mc ω + Ms ω + Ml ω + G ω + R ω) := by
  classical
  letI : IsProbabilityMeasure P := X.isProbability
  let F : Ω → ℝ := fun ω => Term ω + Cash ω
  let σ : ℕ → Ω → ℝ≥0 := fun _ => τ
  have hFI : Integrable F P := by
    change Integrable (fun ω => Term ω + Cash ω) P
    exact hTermI.add hCashI
  have hFsource : ∀ k ω, F ω =
      Real.exp (-(q * (σ k ω : ℝ))) *
        w (if σ k ω = 0 ∨ (σ k ω : ℝ≥0∞) < ruinTime X x D ω then
            x + X.X (σ k ω) ω - rightLimit D (σ k ω) ω
          else riskProcess X x D (σ k ω) ω) +
      (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (σ k ω : ℝ),
        ENNReal.ofReal (Real.exp (-(q * s))) ∂(dividendMeasure D ω)).toReal := by
    intro k ω; dsimp [F, σ]; rw [hTerm ω, hW ω, hCash ω]
  have hZ : MeasurableSet {ω : Ω | τ ω = 0} :=
    avram_p4_f12_stopped_nonnegative_clock_zero_event_measurable 𝓕 τ hτstop
  let A : Set Ω := {ω | τ ω ≠ 0}
  have hA : MeasurableSet A := hZ.compl
  have hPositive : (∫ ω in A, F ω ∂P) ≤ w x * (P A).toReal :=
    (avram_jump6_E_topcap_original_positive_clock_expected_upper
      X hX hBV hν hσ q hq w C hC hw0 hw_cont hw_neg hw_smooth
      hw_gen hw_grad x hx hxc D hD hw_nonneg hjump
      n hn τ hτeq hτmeas hτstop W Cash Term hW hCash hTerm
      hTermMeas hCashI σ (fun _ => F)
      (by intro k; exact hτstop)
      (by intro k ω; exact le_refl _)
      (by intro k ω; exact hFsource k ω)
      (by intro k; exact hFI) hTop) 0
  have hZero : ∀ ω, τ ω = 0 → F ω ≤ w x := by
    intro ω hz; exact avram_ubv_loc6_original_exact_localised_F_zero_clock_le_initial
      X x q w C D hD hjump τ F (by intro ω; exact hFsource 0 ω) ω hz
  by_cases hApos : 0 < (P A).toReal
  · obtain ⟨M', hM'I, hM'0, hM'van, hM'upper⟩ :=
      avram_ubv_gaussian11_conditional_budget_zero_clock_centering
        A hA hApos F hFI (w x) hPositive
    refine ⟨M', (fun _ => 0), (fun _ => 0), (fun _ => 0),
      (fun _ => 0), hM'I, integrable_const 0, integrable_const 0,
      integrable_const 0, integrable_const 0, hM'0, by simp, by simp, ?_, ?_, ?_, ?_⟩
    · exact Filter.Eventually.of_forall (by intro ω hz; exact
        ⟨hM'van ω (by simpa [A] using hz), rfl, rfl⟩)
    · exact Filter.Eventually.of_forall (fun _ => le_refl 0)
    · exact Filter.Eventually.of_forall (fun _ => le_refl 0)
    · exact Filter.Eventually.of_forall (by
        intro ω
        by_cases hz : τ ω = 0
        · simpa [hM'van ω (by simpa [A] using hz), F] using hZero ω hz
        · simpa [F] using hM'upper ω (by simpa [A] using hz))
  · have hA0 : P A = 0 := by
      have hz : (P A).toReal = 0 := le_antisymm (le_of_not_gt hApos) (by positivity)
      rcases (ENNReal.toReal_eq_zero_iff (P A)).mp hz with h0 | htop
      · exact h0
      · exact False.elim ((measure_lt_top P A).ne htop)
    have hout : ∀ᵐ ω ∂P, ω ∉ A := by
      apply (ae_iff).2
      simpa using hA0
    refine ⟨(fun _ => 0), (fun _ => 0), (fun _ => 0),
      (fun _ => 0), (fun _ => 0), integrable_const 0,
      integrable_const 0, integrable_const 0, integrable_const 0,
      integrable_const 0, by simp, by simp, by simp, ?_, ?_, ?_, ?_⟩
    · exact Filter.Eventually.of_forall (by intro ω hz; exact ⟨rfl, rfl, rfl⟩)
    · exact Filter.Eventually.of_forall (fun _ => le_refl 0)
    · exact Filter.Eventually.of_forall (fun _ => le_refl 0)
    · filter_upwards [hout] with ω ho
      have hz : τ ω = 0 := by by_contra hn; exact ho hn
      simpa [F] using hZero ω hz
