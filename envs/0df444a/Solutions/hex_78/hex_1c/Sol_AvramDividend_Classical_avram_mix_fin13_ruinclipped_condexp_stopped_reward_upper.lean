-- Prove2me | solution 1 for AvramDividend.Classical.avram_mix_fin13_ruinclipped_condexp_stopped_reward_upper
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-09T13:25:51.471949+00:00
-- url     : https://prove2.me/submissions/9c1d0f94-b8f9-4d62-a575-e4dc4839b3a4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Probability.Process.Stopping
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_ec.hex_7a.Thm_AvramDividend_Classical_avram_mix_fin15_original_same_space_gaussian_martingale_bracket_cross_public
import Theorems.hex_41.hex_ba.Thm_AvramDividend_Classical_avram_mix_fin15_original_compensated_jump_stopped_martingale_public
import Theorems.hex_01.hex_7d.Thm_AvramDividend_Classical_avram_mix_fin15_original_ito_cash_ledger_two_noise_majorant_public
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
    (q : ℝ) (hq : 0 < q)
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
    (n : ℕ) (hn : 0 < n)
    (σ : Ω → ℝ≥0)
    (hσstop : IsStoppingTime 𝓕.rightCont
      (fun ω => (σ ω : WithTop ℝ≥0)))
    (hσbound : ∀ ω, σ ω ≤ (n : ℝ≥0))
    (hσclip : ∀ ω, σ ω ≤
      (min (ruinTime X x D ω) (n : ℝ≥0∞)).toNNReal)
    (F : Ω → ℝ)
    (hFsource : ∀ ω, F ω =
      Real.exp (-(q * (σ ω : ℝ))) *
        w (if σ ω = 0 ∨
              (σ ω : ℝ≥0∞) < ruinTime X x D ω then
            x + X.X (σ ω) ω - rightLimit D (σ ω) ω
          else riskProcess X x D (σ ω) ω) +
      (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (σ ω : ℝ),
        ENNReal.ofReal (Real.exp (-(q * s)))
        ∂(dividendMeasure D ω)).toReal)
    (hFI : Integrable F P)
    (hFiniteActivity : X.ν (Iio (0 : ℝ)) ≠ ⊤) :
    ∀ᵐ ω ∂P, condExp (𝓕.rightCont 0) P F ω ≤ w x := by
  letI : IsProbabilityMeasure P := X.isProbability
  obtain ⟨R, hRsource, hRadapt, hRint, hRmart, hRbracket, hRcross⟩ :=
    avram_mix_fin15_original_same_space_gaussian_martingale_bracket_cross_public
      X hX hFiniteActivity
  have hJstopped :=
    avram_mix_fin15_original_compensated_jump_stopped_martingale_public
      X hX hFiniteActivity R hRsource hRint hRmart
      n hn σ hσstop hσbound
  obtain ⟨MG, MJ, hMGI, hMJI, hMGzero, hMJzero, hdom0⟩ :=
    avram_mix_fin15_original_ito_cash_ledger_two_noise_majorant_public
      X hX hBV hν hσ q hq w C hC hw0 hw_cont hw_neg
      hw_smooth hw_gen hw_grad x hx hxc D hD hw_nonneg hjump
      n hn σ hσstop hσbound hσclip F hFsource hFI hFiniteActivity
      R hRsource hRadapt hRint hRmart hRbracket hRcross hJstopped
  have hcI : Integrable (fun _ : Ω => w x) P := integrable_const _
  have hsumI : Integrable ((fun _ : Ω => w x) + MG) P :=
    hcI.add hMGI
  have hbigI : Integrable (((fun _ : Ω => w x) + MG) + MJ) P :=
    hsumI.add hMJI
  have hdom :
      ∀ᵐ ω ∂P, F ω ≤ (((fun _ : Ω => w x) + MG) + MJ) ω := by
    filter_upwards [hdom0] with ω hω
    exact hω
  have hmono :
      ∀ᵐ ω ∂P,
        condExp (𝓕.rightCont 0) P F ω ≤
          condExp (𝓕.rightCont 0) P
            (((fun _ : Ω => w x) + MG) + MJ) ω :=
    MeasureTheory.condExp_mono hFI hbigI hdom
  have h1 :=
    MeasureTheory.condExp_add hcI hMGI (𝓕.rightCont 0)
  have h2 :=
    MeasureTheory.condExp_add hsumI hMJI (𝓕.rightCont 0)
  have hconst :
      condExp (𝓕.rightCont 0) P (fun _ : Ω => w x) =
        (fun _ : Ω => w x) :=
    MeasureTheory.condExp_const (𝓕.rightCont.le 0) (w x)
  filter_upwards [hmono, h1, h2, hMGzero, hMJzero] with ω hmonoω h1ω h2ω hGω hJω
  have hce :
      condExp (𝓕.rightCont 0) P
          (((fun _ : Ω => w x) + MG) + MJ) ω = w x := by
    calc
      _ = condExp (𝓕.rightCont 0) P (fun _ : Ω => w x) ω +
            condExp (𝓕.rightCont 0) P MG ω +
            condExp (𝓕.rightCont 0) P MJ ω := by
              rw [h2ω]
              simp only [Pi.add_apply]
              rw [h1ω]
              simp only [Pi.add_apply]
      _ = w x := by rw [congrFun hconst ω, hGω, hJω]; ring
  exact le_trans hmonoω (le_of_eq hce)
