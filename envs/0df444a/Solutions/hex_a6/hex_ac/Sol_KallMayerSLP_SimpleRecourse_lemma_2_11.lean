-- Prove2me | solution 1 for KallMayerSLP.SimpleRecourse.lemma_2_11
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:15:27.359509+00:00
-- url     : https://prove2.me/submissions/d18f7189-74f9-4f9a-a988-c38e5136f732

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib
import Definitions.hex_1c.hex_e8.Def_KallMayerSLP_SimpleRecourse_srt
import Definitions.hex_be.hex_89.Def_KallMayerSLP_SimpleRecourse_expectedSRT

open MeasureTheory Filter Topology
set_option autoImplicit false
open KallMayerSLP.SimpleRecourse

private theorem round5_esrt_eq_integral
    (α β γ : ℝ) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ : Integrable (fun ξ => ξ) Q) (z : ℝ) :
    expectedSRT α β γ Q z = ∫ ξ, srt α β γ z ξ ∂Q := by
  have hu : Integrable (fun ξ => ξ-z) Q := hQ.sub (integrable_const z)
  have hp : Integrable (fun ξ => (ξ-z)⁺) Q := hu.pos_part
  have hn : Integrable (fun ξ => (ξ-z)⁻) Q := hu.neg_part
  unfold expectedSRT srt
  have hnum : Integrable (fun ξ => α * (ξ-z)⁺ + β * (ξ-z)⁻) Q :=
    (hp.const_mul α).add (hn.const_mul β)
  rw [integral_sub hnum (integrable_const γ)]
  simp


private theorem round5_tail_pos (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : Integrable (fun ξ => ξ) P) :
    Tendsto (fun z : ℝ => ∫ ξ, (ξ-z)⁺ ∂P) atTop (𝓝 0) := by
  have hh : Tendsto (fun z : ℝ => ∫ ξ, (ξ-z)⁺ ∂P) atTop
      (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂P)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun ξ : ℝ => |ξ|)
    · exact Filter.Eventually.of_forall (fun z =>
        (hP.sub (integrable_const z)).pos_part.aestronglyMeasurable)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
      exact ae_of_all _ (fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (posPart_nonneg _), posPart_def]
        exact max_le (by linarith [le_abs_self ξ]) (abs_nonneg ξ))
    · simpa only [Real.norm_eq_abs] using hP.norm
    · refine ae_of_all _ (fun ξ => tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_ge_atTop ξ] with z hz
      simp [posPart_def, max_eq_right (sub_nonpos.mpr hz)]
  simpa using hh

private theorem round5_tail_neg (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : Integrable (fun ξ => ξ) P) :
    Tendsto (fun z : ℝ => ∫ ξ, (ξ-z)⁻ ∂P) atBot (𝓝 0) := by
  have hh : Tendsto (fun z : ℝ => ∫ ξ, (ξ-z)⁻ ∂P) atBot
      (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂P)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun ξ : ℝ => |ξ|)
    · exact Filter.Eventually.of_forall (fun z =>
        (hP.sub (integrable_const z)).neg_part.aestronglyMeasurable)
    · filter_upwards [eventually_le_atBot (0 : ℝ)] with z hz
      exact ae_of_all _ (fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (negPart_nonneg _), negPart_def, neg_sub]
        exact max_le (by linarith [neg_le_abs ξ]) (abs_nonneg ξ))
    · simpa only [Real.norm_eq_abs] using hP.norm
    · refine ae_of_all _ (fun ξ => tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_le_atBot ξ] with z hz
      simp [negPart_def, neg_sub, max_eq_right (sub_nonpos.mpr hz)]
  simpa using hh

theorem solution (α β γ : ℝ) (hαβ : 0 ≤ α + β) (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : Integrable (fun ξ => ξ) P) :
    (∀ z : ℝ, expectedSRT α β γ P z = ∫ ξ, srt α β γ z ξ ∂P ∧
      expectedSRT α β γ P z =
        (α * ∫ ξ in Set.Ioi z, (ξ - z) ∂P + β * ∫ ξ in Set.Iic z, (z - ξ) ∂P) - γ) ∧
    Tendsto (fun z => expectedSRT α β γ P z - srt α β γ z (∫ ξ, ξ ∂P)) atBot (𝓝 0) ∧
    Tendsto (fun z => expectedSRT α β γ P z - (α * ((∫ ξ, ξ ∂P) - z) - γ)) atBot (𝓝 0) ∧
    Tendsto (fun z => expectedSRT α β γ P z - srt α β γ z (∫ ξ, ξ ∂P)) atTop (𝓝 0) ∧
    Tendsto (fun z => expectedSRT α β γ P z - (β * (z - ∫ ξ, ξ ∂P) - γ)) atTop (𝓝 0) ∧
    (∀ a : ℝ, P (Set.Iio a) = 0 → ∀ z ≤ a,
      expectedSRT α β γ P z = α * ((∫ ξ, ξ ∂P) - z) - γ ∧
        α * ((∫ ξ, ξ ∂P) - z) - γ = srt α β γ z (∫ ξ, ξ ∂P)) ∧
    (∀ b : ℝ, P (Set.Ioi b) = 0 → ∀ z, b ≤ z →
      expectedSRT α β γ P z = β * (z - ∫ ξ, ξ ∂P) - γ ∧
        β * (z - ∫ ξ, ξ ∂P) - γ = srt α β γ z (∫ ξ, ξ ∂P)) := by
  have hp (z : ℝ) : Integrable (fun ξ => (ξ-z)⁺) P := (hP.sub (integrable_const z)).pos_part
  have hn (z : ℝ) : Integrable (fun ξ => (ξ-z)⁻) P := (hP.sub (integrable_const z)).neg_part
  have hmean (z : ℝ) : (∫ ξ, ξ ∂P)-z = (∫ ξ, (ξ-z)⁺ ∂P) - (∫ ξ, (ξ-z)⁻ ∂P) := by
    calc
      (∫ ξ, ξ ∂P)-z = ∫ ξ, ξ-z ∂P := by
        rw [integral_sub hP (integrable_const z)]
        simp
      _ = ∫ ξ, (ξ-z)⁺-(ξ-z)⁻ ∂P := by
        apply integral_congr_ae
        exact ae_of_all _ (fun ξ => (posPart_sub_negPart (ξ-z)).symm)
      _ = _ := integral_sub (hp z) (hn z)
  have hPN (z : ℝ) : expectedSRT α β γ P z =
      α*(∫ ξ, (ξ-z)⁺ ∂P) + β*(∫ ξ, (ξ-z)⁻ ∂P) - γ := by
    unfold expectedSRT
    rw [integral_add ((hp z).const_mul α) ((hn z).const_mul β),
      integral_const_mul, integral_const_mul]
  have hleft (z : ℝ) : expectedSRT α β γ P z - (α*((∫ ξ, ξ ∂P)-z)-γ) =
      (α+β)*(∫ ξ, (ξ-z)⁻ ∂P) := by
    rw [hPN z, hmean z]
    ring
  have hright (z : ℝ) : expectedSRT α β γ P z - (β*(z-(∫ ξ, ξ ∂P))-γ) =
      (α+β)*(∫ ξ, (ξ-z)⁺ ∂P) := by
    have hm : z-(∫ ξ, ξ ∂P) = (∫ ξ, (ξ-z)⁻ ∂P)-(∫ ξ, (ξ-z)⁺ ∂P) := by
      linarith [hmean z]
    rw [hPN z, hm]
    ring
  have hleftlim : Tendsto
      (fun z => expectedSRT α β γ P z - (α*((∫ ξ, ξ ∂P)-z)-γ)) atBot (𝓝 0) := by
    simpa only [hleft, mul_zero] using (round5_tail_neg P hP).const_mul (α+β)
  have hrightlim : Tendsto
      (fun z => expectedSRT α β γ P z - (β*(z-(∫ ξ, ξ ∂P))-γ)) atTop (𝓝 0) := by
    simpa only [hright, mul_zero] using (round5_tail_pos P hP).const_mul (α+β)
  have hleftval : (fun z => expectedSRT α β γ P z - srt α β γ z (∫ ξ, ξ ∂P)) =ᶠ[atBot]
      (fun z => expectedSRT α β γ P z - (α*((∫ ξ, ξ ∂P)-z)-γ)) := by
    filter_upwards [eventually_le_atBot (∫ ξ, ξ ∂P)] with z hz
    simp [srt, posPart_def, negPart_def, neg_sub,
      max_eq_left (sub_nonneg.mpr hz), max_eq_right (sub_nonpos.mpr hz)]
  have hrightval : (fun z => expectedSRT α β γ P z - srt α β γ z (∫ ξ, ξ ∂P)) =ᶠ[atTop]
      (fun z => expectedSRT α β γ P z - (β*(z-(∫ ξ, ξ ∂P))-γ)) := by
    filter_upwards [eventually_ge_atTop (∫ ξ, ξ ∂P)] with z hz
    simp [srt, posPart_def, negPart_def, neg_sub,
      max_eq_right (sub_nonpos.mpr hz), max_eq_left (sub_nonneg.mpr hz)]
  refine ⟨?_, hleftlim.congr' hleftval.symm, hleftlim,
    hrightlim.congr' hrightval.symm, hrightlim, ?_, ?_⟩
  · intro z
    refine ⟨round5_esrt_eq_integral α β γ P hP z, ?_⟩
    have hpos : (fun ξ : ℝ => (ξ-z)⁺) = (Set.Ioi z).indicator (fun ξ => ξ-z) := by
      funext ξ
      by_cases h : z < ξ
      · simp [h, posPart_def, max_eq_left (sub_nonneg.mpr h.le)]
      · simp [h, posPart_def, max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
    have hneg : (fun ξ : ℝ => (ξ-z)⁻) = (Set.Iic z).indicator (fun ξ => z-ξ) := by
      funext ξ
      by_cases h : ξ ≤ z
      · simp [h, negPart_def, neg_sub, max_eq_left (sub_nonneg.mpr h)]
      · simp [h, negPart_def, neg_sub, max_eq_right (sub_nonpos.mpr (le_of_lt (lt_of_not_ge h)))]
    rw [hPN z, hpos, hneg, integral_indicator measurableSet_Ioi,
      integral_indicator measurableSet_Iic]
  · intro a ha z hz
    have hae : ∀ᵐ ξ ∂P, a ≤ ξ := by
      apply ae_iff.mpr
      simpa only [not_le, Set.Iio_def] using ha
    have hm : a ≤ ∫ ξ, ξ ∂P := by
      simpa using integral_mono_ae (integrable_const a) hP hae
    have hB : (∫ ξ, (ξ-z)⁻ ∂P) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hae] with ξ hξ
      simp [negPart_def, neg_sub, max_eq_right (sub_nonpos.mpr (hz.trans hξ))]
    constructor
    · have h := hleft z
      rw [hB, mul_zero] at h
      exact sub_eq_zero.mp h
    · simp [srt, posPart_def, negPart_def, neg_sub,
        max_eq_left (sub_nonneg.mpr (hz.trans hm)), max_eq_right (sub_nonpos.mpr (hz.trans hm))]
  · intro b hb z hz
    have hae : ∀ᵐ ξ ∂P, ξ ≤ b := by
      apply ae_iff.mpr
      simpa only [not_le, Set.Ioi_def] using hb
    have hm : (∫ ξ, ξ ∂P) ≤ b := by
      simpa using integral_mono_ae hP (integrable_const b) hae
    have hA : (∫ ξ, (ξ-z)⁺ ∂P) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hae] with ξ hξ
      simp [posPart_def, max_eq_right (sub_nonpos.mpr (hξ.trans hz))]
    constructor
    · have h := hright z
      rw [hA, mul_zero] at h
      exact sub_eq_zero.mp h
    · simp [srt, posPart_def, negPart_def, neg_sub,
        max_eq_right (sub_nonpos.mpr (hm.trans hz)), max_eq_left (sub_nonneg.mpr (hm.trans hz))]

