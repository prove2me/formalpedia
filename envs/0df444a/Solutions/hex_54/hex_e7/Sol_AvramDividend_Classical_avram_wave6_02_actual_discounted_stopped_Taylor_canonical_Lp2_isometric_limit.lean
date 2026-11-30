-- Prove2me | solution 1 for AvramDividend.Classical.avram_wave6_02_actual_discounted_stopped_Taylor_canonical_Lp2_isometric_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-01T23:42:13.118314+00:00
-- url     : https://prove2.me/submissions/1a6856bc-091d-46e8-a597-ea24dbaffcca

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_0e.hex_06.Thm_AvramDividend_Classical_avram_wave5_03b_actual_ruin_stopped_full_negative_C2_taylor_predictable_L1_L2
import Theorems.hex_ed.hex_5e.Thm_AvramDividend_Classical_avram_wave6_02_original_rightcont_horizon_discount_weight_predictable_bounded
import Theorems.hex_65.hex_f7.Thm_AvramDividend_Classical_avram_wave4_p1_sigma_finite_l2_band_cutoff_converges
import Theorems.hex_1a.hex_14.Thm_AvramDividend_Classical_avram_wave6_02_actual_discounted_ruin_stopped_Taylor_rightcont_product_MemLp
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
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
      let hML : MemLp GW (2 : ℝ≥0∞) (μ.prod (X.ν.restrict (Iio (0 : ℝ)))) :=
        avram_wave6_02_actual_discounted_ruin_stopped_Taylor_rightcont_product_MemLp
          X x D hD w C u v δ hw hw_cont hw_neg hu hδ hδone huv hv q hq T μ hμ;
      ∀ (B : ℕ → Set (((ℝ≥0 × Ω) × ℝ)))
        (hB : ∀ n, MeasurableSet (B n))
        (hBfinite : ∀ n, (μ.prod (X.ν.restrict (Iio (0 : ℝ)))) (B n) < ⊤)
        (hBmono : Monotone B) (hBcover : (⋃ n, B n) = Set.univ)
        (I : Lp ℝ (2 : ℝ≥0∞) (μ.prod (X.ν.restrict (Iio (0 : ℝ)))) →ₗ[ℝ]
          Lp ℝ (2 : ℝ≥0∞) P)
        (hIso : ∀ v, ‖I v‖ = ‖v‖)
        (hZero : ∀ v, ∫ ω, I v ω ∂P = 0),
      Tendsto (fun n => I ((hML.indicator (hB n)).toLp ((B n).indicator GW)))
        Filter.atTop (nhds (I (hML.toLp GW))) ∧
      (∫ ω, I (hML.toLp GW) ω ∂P) = 0) := by
  classical
  intro a Y H HS GW
  letI : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.rightCont.predictable
  intro hML B hB hBfinite hBmono hBcover I hIso hZero
  let νneg : Measure ℝ := X.ν.restrict (Iio (0 : ℝ))
  let mprod : Measure ((ℝ≥0 × Ω) × ℝ) := μ.prod νneg
  obtain ⟨haM, _, _⟩ :=
    avram_wave6_02_original_rightcont_horizon_discount_weight_predictable_bounded
      (𝓕 := 𝓕) q hq T
  obtain ⟨hHSm, _, _⟩ :=
    avram_wave5_03b_actual_ruin_stopped_full_negative_C2_taylor_predictable_L1_L2
      X x D hD w C u v δ hw hw_cont hw_neg hu hδ hδone huv hv μ hμ
  have hAm : Measurable (fun p : ((ℝ≥0 × Ω) × ℝ) => a p.1) :=
    haM.comp measurable_fst
  have hGWm : Measurable GW := hAm.mul hHSm
  have hEnergy :
      (∫⁻ p : ((ℝ≥0 × Ω) × ℝ), ‖GW p‖ₑ ^ (2 : ℝ) ∂mprod) < ⊤ := by
    have he := hML.eLpNorm_lt_top
    have h := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
      (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).1 he
    simpa [mprod, νneg] using h
  have hCut : Tendsto (fun n =>
      eLpNorm ((B n)ᶜ.indicator GW) (2 : ℝ≥0∞) mprod)
      Filter.atTop (nhds (0 : ℝ≥0∞)) :=
    avram_wave4_p1_sigma_finite_l2_band_cutoff_converges
      mprod GW hGWm hEnergy B hB hBfinite hBmono hBcover
  have hTail : Tendsto (fun n =>
      (eLpNorm ((B n)ᶜ.indicator GW) (2 : ℝ≥0∞) mprod).toReal)
      Filter.atTop (nhds (0 : ℝ)) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).tendsto.comp hCut
  let cut : ℕ → Lp ℝ (2 : ℝ≥0∞) mprod :=
    fun n => (hML.indicator (hB n)).toLp ((B n).indicator GW)
  let full : Lp ℝ (2 : ℝ≥0∞) mprod := hML.toLp GW
  have hBound (n : ℕ) : ‖cut n - full‖ ≤
      (eLpNorm ((B n)ᶜ.indicator GW) (2 : ℝ≥0∞) mprod).toReal := by
    have ht : ‖cut n - full‖ ≤
        ‖(hML.indicator ((hB n).compl)).toLp ((B n)ᶜ.indicator GW)‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [(hML.indicator (hB n)).coeFn_toLp,
        hML.coeFn_toLp,
        (hML.indicator ((hB n).compl)).coeFn_toLp,
        Lp.coeFn_sub (cut n) full] with p hb hf hc hs
      have hpoint : ‖(B n).indicator GW p - GW p‖ ≤
          ‖(B n)ᶜ.indicator GW p‖ := by
        by_cases hp : p ∈ B n <;> simp [Set.indicator, hp, norm_neg]
      calc
        ‖(cut n - full) p‖ = ‖cut n p - full p‖ := congrArg norm hs
        _ = ‖(B n).indicator GW p - GW p‖ := by rw [hb, hf]
        _ ≤ ‖(B n)ᶜ.indicator GW p‖ := hpoint
        _ = ‖((hML.indicator ((hB n).compl)).toLp ((B n)ᶜ.indicator GW)) p‖ :=
          (congrArg norm hc).symm
    calc
      ‖cut n - full‖ ≤
          ‖(hML.indicator ((hB n).compl)).toLp ((B n)ᶜ.indicator GW)‖ := ht
      _ = (eLpNorm ((B n)ᶜ.indicator GW) (2 : ℝ≥0∞) mprod).toReal :=
        Lp.norm_toLp ((B n)ᶜ.indicator GW) (hML.indicator ((hB n).compl))
  have hNorm : Tendsto (fun n => ‖cut n - full‖)
      Filter.atTop (nhds (0 : ℝ)) :=
    squeeze_zero (fun n => norm_nonneg (cut n - full)) hBound hTail
  have hIsoNorm : ∀ n, ‖I (cut n) - I full‖ = ‖cut n - full‖ := by
    intro n
    rw [← map_sub, hIso]
  have hConv : Tendsto (fun n => I (cut n))
      Filter.atTop (nhds (I full)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by
      simpa only [hIsoNorm] using hNorm)
  exact ⟨hConv, hZero full⟩
