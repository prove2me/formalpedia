-- Prove2me | solution 1 for AvramDividend.Classical.avram_pj_workerF_original_rightmesh_localised_nonnegative_payoff_fatou_source
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-21T07:45:11.519835+00:00
-- url     : https://prove2.me/submissions/21de5130-ddbe-4877-aec4-4bcac71eb809
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_f6.hex_6f.Thm_AvramDividend_Classical_avram_pj_workerF_original_rightmesh_cofinal_localiser_stopped_reward_budgets
import Theorems.hex_5e.hex_43.Thm_AvramDividend_Classical_avram_mix_fin18_original_bounded_clock_cofinal_full_reward_eventually_exact
import Theorems.hex_f7.hex_dc.Thm_AvramDividend_Classical_avram_f6_original_rightmesh_all_k_m_bounded_by_horizon_and_ruin
set_option autoImplicit false
open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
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
    ∀ k,
      let ρ : ℕ → Ω → ℝ≥0 := fun m ω =>
        min (τ ω) (σ k ω + ((1 : ℝ≥0) / ((m : ℝ≥0) + 1)))
      let Approx : ℕ → Ω → ℝ := fun m ω =>
        Real.exp (-(q * (ρ m ω : ℝ))) *
          (let V : ℝ → ℝ := fun z =>
             if ENNReal.ofReal z ≤ C then w z
             else w C.toReal + (z - C.toReal)
           V (if ρ m ω = 0 ∨
               (ρ m ω : ℝ≥0∞) < ruinTime X x D ω then
                x + X.X (ρ m ω) ω - rightLimit D (ρ m ω) ω
              else riskProcess X x D (ρ m ω) ω)) +
        (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (ρ m ω : ℝ),
          ENNReal.ofReal (Real.exp (-(q * s)))
          ∂(dividendMeasure D ω)).toReal
      (∀ m, ∃ A : ℕ → Ω → ℝ≥0∞,
        (∀ j, Measurable (A j)) ∧
        (∀ j, (∫⁻ ω, A j ω ∂P) ≤ ENNReal.ofReal (w x)) ∧
        (∀ᵐ ω ∂P, ENNReal.ofReal (Approx m ω) ≤
          liminf (fun j => A j ω) atTop)) := by
  intro k ρ Approx m
  obtain ⟨S, _, hSmono, hSsup, hMeas, hBud⟩ :=
    avram_pj_workerF_original_rightmesh_cofinal_localiser_stopped_reward_budgets
      X hX hBV q hq w C hC hw0 hw_cont hw_neg hw_smooth hw_gen hw_grad
      x hx hxc D hD hw_nonneg hjump n hn τ hτeq hτmeas hτstop
      W Cash Term hW hCash hTerm hTermMeas hCashI σ F
      hσstop hσle hFsource hFI k m
  let localClock : ℕ → Ω → ℝ≥0 := fun j ω => (min (ρ m ω : ℝ≥0∞) (S j ω)).toNNReal
  let V : ℝ → ℝ := fun z => if ENNReal.ofReal z ≤ C then w z else w C.toReal + (z - C.toReal)
  let LocalReward : ℕ → Ω → ℝ := fun j ω => Real.exp (-(q * (localClock j ω : ℝ))) *
      V (if localClock j ω = 0 ∨ (localClock j ω : ℝ≥0∞) < ruinTime X x D ω then
        x + X.X (localClock j ω) ω - rightLimit D (localClock j ω) ω
        else riskProcess X x D (localClock j ω) ω) +
    (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (localClock j ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * s))) ∂(dividendMeasure D ω)).toReal
  have hρBound (ω : Ω) : (ρ m ω : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by
    change (↑(min (τ ω) (σ k ω + 1 / ((m : ℝ≥0) + 1))) : ℝ≥0∞) ≤ ↑n
    exact_mod_cast (avram_f6_original_rightmesh_all_k_m_bounded_by_horizon_and_ruin
      X x C D hD n hn τ hτeq σ hσle k m ω).1
  have hEvent := avram_mix_fin18_original_bounded_clock_cofinal_full_reward_eventually_exact
      X x q V D n (ρ m) hρBound S hSmono hSsup localClock
      (by intro j ω; rfl) (Approx m) LocalReward (by intro ω; rfl) (by intro j ω; rfl)
  have hlim : ∀ᵐ ω ∂P, ENNReal.ofReal (Approx m ω) ≤
      liminf (fun j => ENNReal.ofReal (LocalReward j ω)) atTop := by
    filter_upwards [hEvent] with ω ⟨N, hN⟩
    have heq : (fun j => ENNReal.ofReal (LocalReward j ω)) =ᶠ[atTop]
        (fun _ => ENNReal.ofReal (Approx m ω)) := by
      filter_upwards [Filter.eventually_ge_atTop N] with j hj
      simpa using congrArg ENNReal.ofReal (hN j hj).2
    exact le_of_eq (Filter.Tendsto.liminf_eq
      ((Filter.tendsto_congr' heq).2 tendsto_const_nhds)).symm
  exact ⟨(fun j ω => ENNReal.ofReal (LocalReward j ω)), hMeas, hBud, hlim⟩
