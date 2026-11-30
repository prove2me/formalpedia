-- Prove2me | solution 1 for AvramDividend.Classical.avram_agentB_original_gaussian_prepost_integrable_residuals
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-20T12:51:55.407953+00:00
-- url     : https://prove2.me/submissions/afd373a2-6dab-421c-af12-43bfb3002c09

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_b0.hex_65.Thm_AvramDividend_Classical_avram_ubv_gauss_top14_original_bounded_stop_masked_strict_reward_L1
import Theorems.hex_a6.hex_04.Thm_AvramDividend_Classical_avram_gledger53_original_clipped_physical_source_positive_L1
import Theorems.hex_ad.hex_7f.Thm_AvramDividend_Classical_avram_gledger18_original_topcap_physical_grid_centered
import Theorems.hex_d4.hex_1a.Thm_AvramDividend_Classical_avram_gledger24_original_postpayment_raw_compact_grid_centered
open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false
/-- Finite-mesh original reward, spatial source and both true
pre/post stopped Gaussian Hermite grids have integrable residuals. -/
theorem solution     {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}     {𝓕 : Filtration ℝ≥0 mΩ}     (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)     (hBV : ¬ X.BoundedVariation) (hSigmaNonzero : X.σ ≠ 0)     (hNuZero : X.ν = 0) (q : ℝ) (hq : 0 < q)     (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C) (hTopCap : C = ⊤)     (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0))     (hw_neg : ∀ y < 0, w y = 0)     (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})     (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →       X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)     (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)     (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)     (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)     (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →       (t : ℝ≥0∞) < ruinTime X x D ω →       0 ≤ w (riskProcess X x D t ω))     (hjump
: ∀ ω (t : ℝ≥0),       (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →       rightLimit D t ω - D t ω ≤         w (riskProcess X x D t ω) -           w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))     (n : ℕ) (hn : 0 < n) (τ : Ω → ℝ≥0)     (hτeq : ∀ ω, τ ω = (min (ruinTime X x D ω) (n : ℝ≥0∞)).toNNReal)     (hτstop : IsStoppingTime 𝓕.rightCont (fun ω => (τ ω : WithTop ℝ≥0)))     (ρ : Ω → ℝ≥0)     (hρstop : IsStoppingTime 𝓕.rightCont (fun ω => (ρ ω : WithTop ℝ≥0)))     (hρle : ∀ ω, ρ ω ≤ τ ω)     (j : ℕ)     (hprefix : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → t < ρ ω →       (1 : ℝ) / ((j : ℝ) + 1) ≤ riskProcess X x D t ω ∧       riskProcess X x D t ω ≤ x + ((j : ℝ) + 1)) :
    let H : Ω → ℝ := fun ω =>
      if ρ ω = 0 then w x else
        Real.exp (-(q * (ρ ω : ℝ))) *
          w (riskProcess X x D (ρ ω) ω) +
        (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iio (ρ ω : ℝ),
          ENNReal.ofReal (Real.exp (-(q * s)))
          ∂(dividendMeasure D ω)).toReal
    let S : ℕ → Ω → ℝ := fun m ω =>
      let Δ : ℝ≥0 := (n : ℝ≥0) / ((m : ℝ≥0) + 1)
      let v : ℕ → ℝ≥0 := fun i => min ((i : ℝ≥0) * Δ) (ρ ω)
      let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      let Z : ℕ → ℝ := fun i =>
        x + X.X (v (i + 1)) ω - rightLimit D (v i) ω
      Finset.sum (Finset.range (m + 1)) (fun i =>
        (E (v (i + 1)) - E (v i)) * w (Y (v i)) +
          E (v (i + 1)) * (w (Z i) - w (Y (v i))))
    let M : ℕ → Ω → ℝ := fun m ω =>
      let Δ : ℝ≥0 := (n : ℝ≥0) / ((m : ℝ≥0) + 1)
      ∑ i ∈ Finset.range m,
          let s : ℝ≥0 := (i : ℝ≥0) * Δ
          if s < ρ ω then
            let y := riskProcess X x D s ω
            let Z := X.X (s + Δ) ω - X.X s ω - (Δ : ℝ) * X.c
            Real.exp (-(q * (s : ℝ))) *
              (deriv w y * Z +
                (iteratedDeriv 2 w y / 2) * (Z ^ 2 - (Δ : ℝ) * X.σ ^ 2))
          else 0
    let N : ℕ → Ω → ℝ := fun m ω =>
      let Δ : ℝ≥0 := (n : ℝ≥0) / ((m : ℝ≥0) + 1)
      ∑ i ∈ Finset.range m,
        let s : ℝ≥0 := (i : ℝ≥0) * Δ
        if s < ρ ω then
          let y := x + X.X s ω - rightLimit D s ω
          let Z := X.X (s + Δ) ω - X.X s ω - (Δ : ℝ) * X.c
          Real.exp (-(q * (s : ℝ))) *
            (deriv w y * Z +
              (iteratedDeriv 2 w y / 2) * (Z ^ 2 - (Δ : ℝ) * X.σ ^ 2))
        else 0
    (∀ m, Integrable (fun ω => max (H ω - w x - M m ω) (0 : ℝ)) P) ∧
    (∀ m, Integrable (fun ω => max (S m ω - M m ω) (0 : ℝ)) P) ∧
    (∀ m, Integrable (fun ω => max (N m ω - M m ω) (0 : ℝ)) P) ∧
    (∀ m, Integrable (fun ω => |N m ω - M m ω|) P) := by
  intro H S M N
  letI : IsProbabilityMeasure P := X.isProbability
  have hBound (ω : Ω) : ρ ω ≤ (n : ℝ≥0) := by
    calc
      ρ ω ≤ τ ω := hρle ω
      _ ≤ (n : ℝ≥0) := by rw [hτeq ω]; exact ENNReal.toNNReal_mono (by simp) (min_le_right _ _)
  have hHI : Integrable H P := avram_ubv_gauss_top14_original_bounded_stop_masked_strict_reward_L1 X hX hBV hNuZero q hq w C hC hTopCap hw0 hw_cont hw_neg hw_smooth hw_gen hw_grad x D hD ρ hρstop n hBound
  have hMI (m : ℕ) : Integrable (M m) P := by
    by_cases hm : 0 < m
    · exact (avram_gledger18_original_topcap_physical_grid_centered
        X hX hBV hSigmaNonzero hNuZero q hq w C hC hTopCap hw0 hw_cont
        hw_neg hw_smooth hw_gen hw_grad x hx hxc D hD hw_nonneg hjump
        n hn τ hτeq hτstop ρ hρstop hρle j hprefix m hm).1
    · have hm0 : m = 0 := by omega
      subst m
      simpa [M] using (integrable_const (0 : ℝ) : Integrable (fun _ : Ω => (0 : ℝ)) P)
  have hNI (m : ℕ) : Integrable (N m) P := (avram_gledger24_original_postpayment_raw_compact_grid_centered X hBV hNuZero q (le_of_lt hq) w C hTopCap hw_smooth x hx D hD.1.1 ρ hρstop j n m hprefix).1
  have hSI (m : ℕ) : Integrable (fun ω => max (S m ω) (0 : ℝ)) P := (avram_gledger53_original_clipped_physical_source_positive_L1 X hX hBV hSigmaNonzero hNuZero q hq w C hC hTopCap hw_smooth hw_gen x hx hxc D hD n hn τ hτeq hτstop ρ hρstop hρle j hprefix m).2
  have hSmeas (m : ℕ) : AEStronglyMeasurable (S m) P := (avram_gledger53_original_clipped_physical_source_positive_L1 X hX hBV hSigmaNonzero hNuZero q hq w C hC hTopCap hw_smooth hw_gen x hx hxc D hD n hn τ hτeq hτstop ρ hρstop hρle j hprefix m).1
  have hMax (f : Ω → ℝ) (hf : Integrable f P) :
      Integrable (fun ω => max (f ω) (0 : ℝ)) P := by
    have hL : Integrable (fun ω => ((1 : ℝ) / 2) * (f ω + |f ω|)) P :=
      (hf.add hf.abs).const_mul ((1 : ℝ) / 2)
    have heq : (fun ω => max (f ω) (0 : ℝ)) =
        (fun ω => ((1 : ℝ) / 2) * (f ω + |f ω|)) := by
      funext ω
      by_cases h : 0 ≤ f ω
      · rw [max_eq_left h, abs_of_nonneg h]; ring
      · have hle : f ω ≤ 0 := le_of_lt (lt_of_not_ge h)
        rw [max_eq_right hle, abs_of_nonpos hle]; ring
    rw [heq]
    exact hL
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m
    exact hMax _ ((hHI.sub (integrable_const (w x))).sub (hMI m))
  · intro m
    let B : Ω → ℝ := fun ω => max (S m ω) (0 : ℝ) + |M m ω|
    have hBI : Integrable B P := (hSI m).add (hMI m).abs
    have hSm : AEStronglyMeasurable (fun ω => max (S m ω - M m ω) (0 : ℝ)) P :=
      (((hSmeas m).sub (hMI m).aestronglyMeasurable).aemeasurable.max
        aemeasurable_const).aestronglyMeasurable
    have hNonneg : ∀ᵐ ω ∂P, 0 ≤ max (S m ω - M m ω) (0 : ℝ) :=
      Filter.Eventually.of_forall (fun ω => le_max_right _ _)
    have hLe : ∀ᵐ ω ∂P, max (S m ω - M m ω) (0 : ℝ) ≤ B ω := by
      apply Filter.Eventually.of_forall
      intro ω; dsimp [B]; have h₁ := le_max_left (S m ω) (0 : ℝ)
      have h₂ := neg_le_abs (M m ω)
      have h₃ := le_max_right (S m ω) (0 : ℝ); have h₄ := abs_nonneg (M m ω)
      exact max_le (by linarith) (by linarith)
    exact hBI.mono_nonneg hSm hNonneg hLe
  · intro m
    exact hMax _ ((hNI m).sub (hMI m))
  · intro m
    exact ((hNI m).sub (hMI m)).abs
