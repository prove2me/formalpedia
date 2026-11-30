-- Prove2me | solution 1 for AvramDividend.Classical.avram_wave6_02_actual_discounted_Taylor_physical_signed_compensator_cutoff_error_le_L1_tail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-02T08:02:34.07342+00:00
-- url     : https://prove2.me/submissions/7cec5269-8fed-46b6-9ed9-c08f62217bfc

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_1a.hex_14.Thm_AvramDividend_Classical_avram_wave6_02_actual_discounted_ruin_stopped_Taylor_rightcont_product_MemLp
import Theorems.hex_84.hex_54.Thm_AvramDividend_Classical_avram_wave6_02_actual_discounted_stopped_Taylor_rightcont_physical_product_L1_energy
import Theorems.hex_fc.hex_29.Thm_AvramDividend_Classical_avram_wave6_02_actual_discounted_ruin_stopped_Taylor_predictable_product_Integrable
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsDividendStrategy 𝓕 D)
    (w : ℝ → ℝ) (C u v δ : ℝ)
    (hw : ContDiffOn ℝ 2 w (Ioo 0 C))
    (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y : ℝ, y < 0 → w y = 0)
    (hu : 0 < u) (hδ : 0 < δ) (hδone : δ ≤ 1)
    (huv : u + δ < v) (hv : v < C)
    (q : ℝ) (hq : 0 ≤ q) (T : ℝ≥0)
    (μ : @Measure (ℝ≥0 × Ω) (𝓕.rightCont.predictable))
    (hμ : μ Set.univ < ⊤) :
    let a : (ℝ≥0 × Ω) → ℝ := fun p =>
      if p.1 ≤ T then Real.exp (-(q * (p.1 : ℝ))) else 0
    let Y : ℝ≥0 × Ω → ℝ := fun p => Function.leftLim
      (fun s : ℝ≥0 => x + X.X s p.2 - rightLimit D s p.2) p.1
    let H : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      (if Y p.1 ∈ Icc (u + δ) v then
        w (Y p.1 + p.2) - w (Y p.1) else 0) -
      (if -1 < p.2 then
        p.2 * (if Y p.1 ∈ Icc (u + δ) v then deriv w (Y p.1) else 0)
        else 0)
    let HS : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      (if (p.1.1 : ℝ≥0∞) ≤ ruinTime X x D p.1.2 then (1 : ℝ) else 0) * H p
    let GW : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p => a p.1 * HS p
    (letI : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.rightCont.predictable;
      ∀ (A : Set (((ℝ≥0 × Ω) × ℝ))) (hA : MeasurableSet A),
      |(∫ p, A.indicator GW p
          ∂(μ.prod (X.ν.restrict (Iio (0 : ℝ))))) -
        (∫ p, GW p
          ∂(μ.prod (X.ν.restrict (Iio (0 : ℝ)))))| ≤
      (∫ p, |(Aᶜ).indicator GW p|
        ∂(μ.prod (X.ν.restrict (Iio (0 : ℝ))))) ) := by
  classical
  intro a Y H HS GW
  letI : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.rightCont.predictable
  intro A hA
  let mprod : Measure ((ℝ≥0 × Ω) × ℝ) :=
    μ.prod (X.ν.restrict (Iio (0 : ℝ)))
  have hInt : Integrable GW mprod :=
    avram_wave6_02_actual_discounted_ruin_stopped_Taylor_predictable_product_Integrable
      X x D hD w C u v δ hw hw_cont hw_neg hu hδ hδone huv hv q hq T μ hμ
  have hComp : Integrable ((Aᶜ).indicator GW) mprod :=
    hInt.indicator hA.compl
  have hCut : Integrable (A.indicator GW) mprod :=
    hInt.indicator hA
  have hEqPoint (p : ((ℝ≥0 × Ω) × ℝ)) :
      GW p = (Aᶜ).indicator GW p + A.indicator GW p := by
    have h := congrFun (Set.indicator_compl_add_self A GW) p
    simpa only [Pi.add_apply] using h.symm
  have hEqIntegral :
      (∫ p, GW p ∂mprod) =
        (∫ p, (Aᶜ).indicator GW p ∂mprod) +
        (∫ p, A.indicator GW p ∂mprod) := by
    calc
      (∫ p, GW p ∂mprod) =
          (∫ p, ((Aᶜ).indicator GW p + A.indicator GW p) ∂mprod) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall hEqPoint
      _ = _ := integral_add hComp hCut
  have hDiff :
      (∫ p, A.indicator GW p ∂mprod) - (∫ p, GW p ∂mprod) =
        -(∫ p, (Aᶜ).indicator GW p ∂mprod) := by
    linarith only [hEqIntegral]
  calc
    |(∫ p, A.indicator GW p ∂mprod) - (∫ p, GW p ∂mprod)| =
        |∫ p, (Aᶜ).indicator GW p ∂mprod| := by rw [hDiff, abs_neg]
    _ ≤ (∫ p, |(Aᶜ).indicator GW p| ∂mprod) := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (fun p => (Aᶜ).indicator GW p)
          (μ := mprod))
