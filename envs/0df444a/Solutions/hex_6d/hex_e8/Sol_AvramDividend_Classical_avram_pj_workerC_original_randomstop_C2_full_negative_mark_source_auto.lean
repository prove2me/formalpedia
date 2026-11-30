-- Prove2me | solution 1 for AvramDividend.Classical.avram_pj_workerC_original_randomstop_C2_full_negative_mark_source_auto
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-19T11:16:47.011496+00:00
-- url     : https://prove2.me/submissions/c51f0fce-4654-4ee9-8b42-22853b548ab9

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_d9.hex_72.Thm_AvramDividend_Classical_avram_wave6_04_actual_randomstop_C2_generator_clock_L1_and_true_source_negative_jump_compensation
import Theorems.hex_b8.hex_0e.Thm_AvramDividend_Classical_avram_wave6_02_actual_levy_negative_quadratic_canonical_finite_mark_bands
import Theorems.hex_6a.hex_40.Thm_AvramDividend_Classical_avram_p4_f_assembly_original_rightcont_source_future_of_P2
import Theorems.hex_7a.hex_27.Thm_AvramDividend_Classical_avram_wave5_03_actual_true_clock_initial_future_rectangles_force_finite_mark_band
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D) (w : ℝ → ℝ) (C u v δ : ℝ)
    (hw : ContDiffOn ℝ 2 w (Ioo 0 C)) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y : ℝ, y < 0 → w y = 0) (hu : 0 < u) (hδ : 0 < δ) (hδone : δ ≤ 1)
    (huv : u + δ < v) (hv : v < C) :
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 | 0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map (fun u : ℝ≥0 => (u, X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
    let K : Ω → @Measure ((ℝ≥0 × Ω) × ℝ)
        (@Prod.instMeasurableSpace _ _ (𝓕.rightCont.predictable)
          (inferInstance : MeasurableSpace ℝ)) := fun ω =>
      @Measure.map (ℝ≥0 × ℝ) ((ℝ≥0 × Ω) × ℝ) (inferInstance : MeasurableSpace (ℝ≥0 × ℝ))
        (@Prod.instMeasurableSpace _ _ (𝓕.rightCont.predictable)
          (inferInstance : MeasurableSpace ℝ)) (fun p : ℝ≥0 × ℝ => ((p.1, ω), p.2)) (NX ω)
    ∀     (M : @Measure ((ℝ≥0 × Ω) × ℝ)
      (@Prod.instMeasurableSpace _ _ (𝓕.rightCont.predictable)
        (inferInstance : MeasurableSpace ℝ))) (hM : M = P.bind K) (T : ℝ≥0)
    (S : Set ((ℝ≥0 × Ω) × ℝ)) (hST : S = {p | p.1.1 ≤ T}) (MT N : @Measure ((ℝ≥0 × Ω) × ℝ)
      (@Prod.instMeasurableSpace _ _ (𝓕.rightCont.predictable)
        (inferInstance : MeasurableSpace ℝ))) (hMT : MT = M.restrict S)
    (μ : @Measure (ℝ≥0 × Ω) (𝓕.rightCont.predictable)) (hμ : μ Set.univ < ⊤)
    (hμclock : ∀ A : Set (ℝ≥0 × Ω), MeasurableSet[𝓕.rightCont.predictable] A →
        μ A = ((((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).map Real.toNNReal).prod P) A)
    (hN : N = (letI : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.rightCont.predictable
      μ.prod (X.ν.restrict (Iio (0 : ℝ))))) (τ : Ω → ℝ≥0∞) (hτ : IsStoppingTime 𝓕.rightCont τ)
    (q : ℝ) (hq : 0 ≤ q) (A : ℕ → Set ℝ) (hAm : ∀ n, MeasurableSet (A n))
    (hAneg : ∀ n, A n ⊆ Iio (0 : ℝ)) (hAanti : Antitone A) (hAempty : (⋂ n, A n) = ∅),
    let a : (ℝ≥0 × Ω) → ℝ := fun p =>
      (if p.1 ≤ T then Real.exp (-(q * (p.1 : ℝ))) else 0) *
      (if (p.1 : ℝ≥0∞) ≤ τ p.2 then (1 : ℝ) else 0)
    let Y : ℝ≥0 × Ω → ℝ := fun p => Function.leftLim
      (fun s : ℝ≥0 => x + X.X s p.2 - rightLimit D s p.2) p.1
    let J : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      (if Y p.1 ∈ Icc (u + δ) v then w (Y p.1 + p.2) - w (Y p.1) else 0) - (if -1 < p.2 then
        p.2 * (if Y p.1 ∈ Icc (u + δ) v then deriv w (Y p.1) else 0) else 0)
    let HS : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      (if (p.1.1 : ℝ≥0∞) ≤ ruinTime X x D p.1.2 then (1 : ℝ) else 0) * J p
    let GW : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p => a p.1 * HS p
    let JG : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      (if (p.1.1 : ℝ≥0∞) ≤ ruinTime X x D p.1.2 then (1 : ℝ) else 0) *
      (if Y p.1 ∈ Icc (u + δ) v then
        SpectrallyNegativeLevy.generatorIntegrand w (Y p.1) p.2 else 0)
    let AT : ℕ → Set (ℝ≥0 × ℝ) := fun n => {p | p.2 ∈ A n}
    let F : Ω → (ℝ≥0 × ℝ) → ℝ := fun ω p => GW ((p.1, ω), p.2)
    Integrable (fun p : ℝ≥0 × Ω => ∫ z in Iio (0 : ℝ), JG (p,z) ∂X.ν) μ ∧ Integrable (fun ω =>
      ∫ p, GW ((p.1, ω), p.2) ∂(NX ω)) P ∧ (∫ ω, (∫ p, GW ((p.1, ω), p.2) ∂(NX ω)) ∂P) =
      (∫ p : ℝ≥0 × Ω, a p * (∫ z in Iio (0 : ℝ), JG (p, z) ∂X.ν) ∂μ) ∧ (∀ᵐ ω ∂P,
      Integrable (F ω) (NX ω) ∧ Integrable (fun p => F ω p * F ω p) (NX ω) ∧
      Tendsto (fun n : ℕ => ∫ p, (AT n).indicator (F ω) p ∂(NX ω)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => ∫ p, (AT n).indicator (fun p => |F ω p|) p ∂(NX ω)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => ∫ p, (AT n).indicator (fun p => F ω p * F ω p) p ∂(NX ω))
        atTop (𝓝 0)) := by
  intro NX K M hM T S hST MT N hMT μ hμ hμclock hN
    τ hτ q hq A hAm hAneg hAanti hAempty
  obtain ⟨B, hBm, hBfinite, hBmono, hBcover⟩ :=
    avram_wave6_02_actual_levy_negative_quadratic_canonical_finite_mark_bands X
  have hFuture : ∀ (i : ℝ≥0) (E : Set Ω) (C' : Set ℝ),
      MeasurableSet[𝓕.rightCont i] E → MeasurableSet C' →
      MT ((Set.Ioi i ×ˢ E) ×ˢ C') =
        N ((Set.Ioi i ×ˢ E) ×ˢ C') := by
    intro i E C' hE hC
    rw [hMT, hST]
    exact avram_p4_f_assembly_original_rightcont_source_future_of_P2
      X T NX (by intro ω; rfl) K (by intro ω; rfl)
      M hM μ hμclock N hN i E hE C' hC
  have hLocal : ∀ k, MT ((Set.univ : Set (ℝ≥0 × Ω)) ×ˢ B k) ≠ ∞ := by
    intro k
    exact avram_wave5_03_actual_true_clock_initial_future_rectangles_force_finite_mark_band
      X K (by intro ω; rfl) M hM T S MT N hMT
      μ hμ hμclock hN (B k) (hBm k) (hBfinite k) hFuture
  exact avram_wave6_04_actual_randomstop_C2_generator_clock_L1_and_true_source_negative_jump_compensation
    X x D hD w C u v δ hw hw_cont hw_neg hu hδ hδone huv hv
    M hM T S hST MT N hMT μ hμ hμclock hN
    B hBm hBmono hBcover hLocal hFuture τ hτ q hq
    A hAm hAneg hAanti hAempty
