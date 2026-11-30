-- Prove2me | solution 2 for AvramDividend.Classical.avram_gb37_original_finitecap_linear_grid_event_mean_vanish
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-11T10:08:16.603659+00:00
-- url     : https://prove2.me/submissions/fae9c805-f36c-49b5-a294-e09982481841

import Mathlib
import Theorems.hex_8c.hex_08.Thm_AvramDividend_Classical_avram_gfinite42_original_compact_diagonal_gaussian_grid_centered
import Theorems.hex_5c.hex_66.Thm_AvramDividend_Classical_avram_gb24_original_finitecap_quadratic_grid_L1_vanish
import Theorems.hex_ff.hex_3e.Thm_AvramDividend_Classical_avram_gb27_original_finitecap_quadratic_grid_integrable
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Filter Set AvramDividend.Classical
open scoped ENNReal NNReal Topology
noncomputable section
/-- Derive vanishing initial-event means of original linear Gaussian grids from
centred original combined grids and vanishing quadratic corrections. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (hν : X.ν = 0) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C) (hFiniteCap : C ≠ ⊤)
    (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω))
    (hjump : ∀ ω (t : ℝ≥0), (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤ w (riskProcess X x D t ω) -
        w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (n : ℕ) (hn : 0 < n) (τ : Ω → ℝ≥0)
    (hτeq : ∀ ω, τ ω = (min (ruinTime X x D ω) (n : ℝ≥0∞)).toNNReal)
    (hτmeas : Measurable (fun ω => (τ ω : ℝ)))
    (hτstop : IsStoppingTime 𝓕.rightCont (fun ω => (τ ω : WithTop ℝ≥0))) (σ : ℕ → Ω → ℝ≥0)
    (hσstop : ∀ k, IsStoppingTime 𝓕.rightCont (fun ω => (σ k ω : WithTop ℝ≥0)))
    (hσle : ∀ k ω, σ k ω ≤ τ ω) :
    ∀ k (ρ : Ω → ℝ≥0)
      (hρstop : IsStoppingTime 𝓕.rightCont (fun ω => (ρ ω : WithTop ℝ≥0)))
      (hρle : ∀ ω, ρ ω ≤ σ k ω)
      (δ : ℝ) (hδ : 0 < δ)
      (hFloor : ∀ ω (t : ℝ≥0), 0 < t → t < ρ ω → δ ≤ riskProcess X x D t ω)
      (A : Set Ω), MeasurableSet[𝓕.rightCont 0] A →
    ∀ (j : ℕ),
      let L : ℕ → Ω → ℝ := fun m ω =>
        let Δ : ℝ≥0 := (n : ℝ≥0) / ((m + 1 : ℕ) : ℝ≥0)
        let s : ℕ → ℝ≥0 := fun i => (i : ℝ≥0) * Δ
        let a : ℝ := δ / 2
        let b : ℝ := C.toReal * (((j + 1 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ))
        let Y : ℕ → Ω → ℝ := fun i η =>
          x + X.X (s i) η - rightLimit D (s i) η
        let Z : ℕ → Ω → ℝ := fun i η =>
          X.X (s i + Δ) η - X.X (s i) η - (Δ : ℝ) * X.c
        let G : ℕ → Ω → ℝ := fun i η =>
          if s i < ρ η then Real.exp (-(q * (s i : ℝ))) *
            (if Y i η ∈ Icc a b then deriv w (Y i η) else 1)
          else 0
        let H : ℕ → Ω → ℝ := fun i η =>
          if s i < ρ η then (1 / 2 : ℝ) *
            Real.exp (-(q * (s i : ℝ))) *
            (if Y i η ∈ Icc a b then iteratedDeriv 2 w (Y i η) else 0)
          else 0
        (Finset.range (m + 1)).sum (fun i => G i ω * Z i ω)
      Tendsto (fun m : ℕ => ∫ ω in A, L m ω ∂P) atTop (𝓝 (0 : ℝ)) := by
  classical
  intro k ρ hρstop hρle δ hδ hFloor A hA j
  let L : ℕ → Ω → ℝ := fun m ω =>
          let Δ : ℝ≥0 := (n : ℝ≥0) / ((m + 1 : ℕ) : ℝ≥0)
          let s : ℕ → ℝ≥0 := fun i => (i : ℝ≥0) * Δ
          let a : ℝ := δ / 2
          let b : ℝ := C.toReal * (((j + 1 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ))
          let Y : ℕ → Ω → ℝ := fun i η =>
            x + X.X (s i) η - rightLimit D (s i) η
          let Z : ℕ → Ω → ℝ := fun i η =>
            X.X (s i + Δ) η - X.X (s i) η - (Δ : ℝ) * X.c
          let G : ℕ → Ω → ℝ := fun i η =>
            if s i < ρ η then Real.exp (-(q * (s i : ℝ))) *
              (if Y i η ∈ Icc a b then deriv w (Y i η) else 1)
            else 0
          (Finset.range (m + 1)).sum (fun i => G i ω * Z i ω)
  let Q : ℕ → Ω → ℝ := fun m ω =>
          let Δ : ℝ≥0 := (n : ℝ≥0) / ((m + 1 : ℕ) : ℝ≥0)
          let s : ℕ → ℝ≥0 := fun i => (i : ℝ≥0) * Δ
          let a : ℝ := δ / 2
          let b : ℝ := C.toReal * (((j + 1 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ))
          let Y : ℕ → Ω → ℝ := fun i η =>
            x + X.X (s i) η - rightLimit D (s i) η
          let Z : ℕ → Ω → ℝ := fun i η =>
            X.X (s i + Δ) η - X.X (s i) η - (Δ : ℝ) * X.c
          let H : ℕ → Ω → ℝ := fun i η =>
            if s i < ρ η then (1 / 2 : ℝ) *
              Real.exp (-(q * (s i : ℝ))) *
              (if Y i η ∈ Icc a b then iteratedDeriv 2 w (Y i η) else 0)
            else 0
          (Finset.range (m + 1)).sum (fun i =>
            H i ω * (Z i ω ^ 2 - (Δ : ℝ) * X.σ ^ 2))
  change Tendsto (fun m : ℕ => ∫ ω in A, L m ω ∂P)
    atTop (𝓝 (0 : ℝ))
  have hQintegrable (m : ℕ) : IntegrableOn (Q m) A P := by
    exact avram_gb27_original_finitecap_quadratic_grid_integrable
      X hX hBV hν q hq w C hC hFiniteCap hw0 hw_cont hw_neg
      hw_smooth hw_gen hw_grad x hx hxc D hD hw_nonneg hjump
      n hn τ hτeq hτmeas hτstop σ hσstop hσle
      k ρ hρstop hρle δ hδ hFloor A hA j m
  have hQsmall : Tendsto (fun m : ℕ => ∫ ω in A, |Q m ω| ∂P) atTop (𝓝 (0 : ℝ)) := by
    exact avram_gb24_original_finitecap_quadratic_grid_L1_vanish
      X hX hBV hν q hq w C hC hFiniteCap hw0 hw_cont hw_neg
      hw_smooth hw_gen hw_grad x hx hxc D hD hw_nonneg hjump
      n hn τ hτeq hτmeas hτstop σ hσstop hσle
      k ρ hρstop hρle δ hδ hFloor A hA j
  have hCombined (m : ℕ) :
      IntegrableOn (fun ω => L m ω + Q m ω) A P ∧
      (∫ ω in A, L m ω + Q m ω ∂P) = 0 := by
    have h := avram_gfinite42_original_compact_diagonal_gaussian_grid_centered
      X hX hBV hν q hq w C hC hFiniteCap hw0 hw_cont hw_neg
      hw_smooth hw_gen hw_grad x hx hxc D hD hw_nonneg hjump
      n hn τ hτeq hτmeas hτstop σ hσstop hσle
      k ρ hρstop hρle δ hδ hFloor A hA (fun _ : ℕ => m)
    constructor
    · simpa only [Finset.sum_add_distrib] using (h.1 j)
    · simpa only [Finset.sum_add_distrib] using (h.2 j)
  have hLintegrable (m : ℕ) : IntegrableOn (L m) A P := by
    have ht := (hCombined m).1.sub (hQintegrable m)
    convert ht using 1
    ext ω
    change L m ω = (L m ω + Q m ω) - Q m ω
    ring
  have hLmean (m : ℕ) :
      (∫ ω in A, L m ω ∂P) =
        -(∫ ω in A, Q m ω ∂P) := by
    have hc := (hCombined m).2
    rw [integral_add (hLintegrable m) (hQintegrable m)] at hc
    linarith
  have hQbound (m : ℕ) :
      |∫ ω in A, Q m ω ∂P| ≤
        ∫ ω in A, |Q m ω| ∂P := by
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := P.restrict A) (f := Q m))
  have hNeg : Tendsto (fun m : ℕ => -(∫ ω in A, |Q m ω| ∂P))
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [neg_zero] using hQsmall.neg
  have hQmean : Tendsto (fun m : ℕ => ∫ ω in A, Q m ω ∂P) atTop (𝓝 (0 : ℝ)) := by
    apply Filter.Tendsto.squeeze hNeg hQsmall
    · intro m
      exact (abs_le.mp (hQbound m)).1
    · intro m
      exact (abs_le.mp (hQbound m)).2
  simpa only [hLmean, neg_zero] using hQmean.neg
