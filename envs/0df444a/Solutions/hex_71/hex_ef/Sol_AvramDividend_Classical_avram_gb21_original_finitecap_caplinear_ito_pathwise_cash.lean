-- Prove2me | solution 1 for AvramDividend.Classical.avram_gb21_original_finitecap_caplinear_ito_pathwise_cash
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-14T13:06:23.560743+00:00
-- url     : https://prove2.me/submissions/05e31361-d7da-4697-afe0-ab0c0e3419b2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_7a.hex_76.Thm_AvramDividend_Classical_avram_gbB21_original_caplinear_finitegrid_positive_excess_L1_vanish
import Theorems.hex_60.hex_36.Thm_AvramDividend_Classical_avram_gbB23_integrable_L1_positive_excess_to_ae_bound
import Theorems.hex_5d.hex_9c.Thm_AvramDividend_Classical_avram_gfinite28_original_bounded_stop_masked_strict_reward_L1
import Theorems.hex_8c.hex_08.Thm_AvramDividend_Classical_avram_gfinite42_original_compact_diagonal_gaussian_grid_centered
import Theorems.hex_53.hex_77.Thm_AvramDividend_Classical_avram_gb26_original_finitecap_strip_event_integrable
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing) (hBV : ¬ X.BoundedVariation) (hν : X.ν = 0) (q : ℝ) (hq : 0 < q) (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0
< C) (hFiniteCap : C ≠ ⊤) (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0)) (hw_neg : ∀ y < 0, w y = 0) (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C}) (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0) (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y) (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C) (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D) (hw_nonneg : ∀ ω
(t : ℝ≥0), 0 < t → (t : ℝ≥0∞) < ruinTime X x D ω → 0 ≤ w (riskProcess X x D t ω)) (hjump : ∀ ω (t : ℝ≥0), (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) → rightLimit D t ω - D t ω ≤ w (riskProcess X x D t ω) - w (riskProcess X x D t ω -
(rightLimit D t ω - D t ω))) (n : ℕ) (hn : 0 < n) (τ : Ω → ℝ≥0) (hτeq : ∀ ω, τ ω = (min (ruinTime X x D ω) (n : ℝ≥0∞)).toNNReal) (hτmeas : Measurable (fun ω => (τ ω : ℝ))) (hτstop : IsStoppingTime 𝓕.rightCont (fun ω => (τ ω : WithTop ℝ≥0)))
(σ : ℕ → Ω → ℝ≥0) (hσstop : ∀ k, IsStoppingTime 𝓕.rightCont (fun ω => (σ k ω : WithTop ℝ≥0))) (hσle : ∀ k ω, σ k ω ≤ τ ω) : ∀ k (ρ : Ω → ℝ≥0) (hρstop : IsStoppingTime 𝓕.rightCont (fun ω => (ρ ω : WithTop ℝ≥0))) (hρle : ∀ ω, ρ ω ≤ σ k ω) (δ
: ℝ) (hδ : 0 < δ) (hFloor : ∀ ω (t : ℝ≥0), 0 < t → t < ρ ω → δ ≤ riskProcess X x D t ω) (A : Set Ω), MeasurableSet[𝓕.rightCont 0] A → ∀ (j : ℕ),
      let M : ℕ → Ω → ℝ := fun m ω =>
        let Δ : ℝ≥0 := (n : ℝ≥0) / ((m + 1 : ℕ) : ℝ≥0)
        let s : ℕ → ℝ≥0 := fun i => (i : ℝ≥0) * Δ
        let a : ℝ := δ / 2
        let b : ℝ := C.toReal * (((j + 1 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ))
        let Y : ℕ → Ω → ℝ := fun i η => x + X.X (s i) η - rightLimit D (s i) η
        let Z : ℕ → Ω → ℝ := fun i η => X.X (s i + Δ) η - X.X (s i) η - (Δ : ℝ) * X.c
        let G : ℕ → Ω → ℝ := fun i η => if s i < ρ η then Real.exp (-(q * (s i : ℝ))) * (if Y i η ∈ Icc a b then deriv w (Y i η) else 1) else 0
        let H : ℕ → Ω → ℝ := fun i η => if s i < ρ η then (1 / 2 : ℝ) * Real.exp (-(q * (s i : ℝ))) * (if Y i η ∈ Icc a b then iteratedDeriv 2 w (Y i η) else 0) else 0
        (Finset.range (m + 1)).sum (fun i => G i ω * Z i ω + H i ω * (Z i ω ^ 2 - (Δ : ℝ) * X.σ ^ 2))
      ∀ (N : Ω → ℝ), Integrable N P → Tendsto (fun m : ℕ => ∫ ω in A, |N ω - M m ω| ∂P) atTop (𝓝 (0 : ℝ)) →
        let b : ℝ := C.toReal * (((j + 1 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ))
        let F : Ω → ℝ := fun ω => if ρ ω = 0 then w x else Real.exp (-(q * (ρ ω : ℝ))) * w (riskProcess X x D (ρ ω) ω) + (∫⁻ z in paymentTimes (ruinTime X x D ω) ∩ Iio (ρ ω : ℝ), ENNReal.ofReal (Real.exp (-(q * z))) ∂(dividendMeasure D ω)).toReal
        let Occ : Ω → ℝ := fun ω => ∫ t in Ioo (0 : ℝ) (n : ℝ), if t < (ρ ω : ℝ) ∧ b < riskProcess X x D (Real.toNNReal t) ω then (1 : ℝ) else 0 ∂volume
        ∀ᵐ ω ∂(P.restrict A), F ω - w x ≤ N ω + ((w C.toReal - w b) - (C.toReal - b)) + max X.c 0 * Occ ω := by
  classical
  letI : IsProbabilityMeasure P := X.isProbability
  intro k ρ hρstop hρle δ hδ hFloor A hA j M N hNI hL1
  let b : ℝ := C.toReal * (((j + 1 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ))
  let F : Ω → ℝ := fun ω => if ρ ω = 0 then w x else Real.exp (-(q * (ρ ω : ℝ))) * w (riskProcess X x D (ρ ω) ω) + (∫⁻ z in paymentTimes (ruinTime X x D ω) ∩ Iio (ρ ω : ℝ), ENNReal.ofReal (Real.exp (-(q * z))) ∂(dividendMeasure D ω)).toReal
  let Occ : Ω → ℝ := fun ω => ∫ t in Ioo (0 : ℝ) (n : ℝ), if t < (ρ ω : ℝ) ∧ b < riskProcess X x D (Real.toNNReal t) ω then (1 : ℝ) else 0 ∂volume
  let B : Ω → ℝ := fun ω => ((w C.toReal - w b) - (C.toReal - b)) + max X.c 0 * Occ ω
  have hBound (ω : Ω) : ρ ω ≤ (n : ℝ≥0) := by
    calc
      ρ ω ≤ σ k ω := hρle ω
      _ ≤ τ ω := hσle k ω
      _ = (min (ruinTime X x D ω) (n : ℝ≥0∞)).toNNReal := hτeq ω
      _ ≤ (n : ℝ≥0) := by
        simpa using ENNReal.toNNReal_mono (by simp) (min_le_right (ruinTime X x D ω) (n : ℝ≥0∞))
  have hFInt : Integrable F P := by
    simpa [F] using (avram_gfinite28_original_bounded_stop_masked_strict_reward_L1 X x C hFiniteCap hxc D hD w hw_cont hw_neg q hq ρ hρstop n hBound)
  have hFOn : IntegrableOn F A P := hFInt.integrableOn
  have hMInt (m : ℕ) : IntegrableOn (M m) A P := by
    obtain ⟨hGrid, _⟩ := avram_gfinite42_original_compact_diagonal_gaussian_grid_centered X hX hBV hν q hq w C hC hFiniteCap hw0 hw_cont hw_neg hw_smooth hw_gen hw_grad x hx hxc D hD hw_nonneg hjump n hn τ hτeq hτmeas hτstop σ hσstop hσle k ρ hρstop hρle δ hδ hFloor A hA (fun _ => m)
    simpa [M] using hGrid j
  have hOccI : IntegrableOn Occ A P := by
    have hh := avram_gb26_original_finitecap_strip_event_integrable X hX hBV hν q hq w C hC hFiniteCap hw0 hw_cont hw_neg hw_smooth hw_gen hw_grad x hx hxc D hD hw_nonneg hjump n hn τ hτeq hτmeas hτstop σ hσstop hσle k ρ hρstop hρle δ hδ hFloor A hA j
    simpa [Occ, b] using hh.1
  have hBI : IntegrableOn B A P := by
    dsimp [B]
    exact (integrable_const _).add (hOccI.const_mul _)
  have hNIOn : IntegrableOn N A P := hNI.integrableOn
  have hBase : IntegrableOn (fun ω => F ω - w x) A P := hFOn.sub (integrable_const _)
  have hR : Tendsto (fun m => ∫ ω in A, max ((F ω - w x) - M m ω - B ω) 0 ∂P) atTop (𝓝 (0 : ℝ)) := by
    have hh := avram_gbB21_original_caplinear_finitegrid_positive_excess_L1_vanish X hX hBV hν q hq w C hC hFiniteCap hw0 hw_cont hw_neg hw_smooth hw_gen hw_grad x hx hxc D hD hw_nonneg hjump n hn τ hτeq hτmeas hτstop σ hσstop hσle k ρ hρstop hρle δ hδ hFloor A hA j
    have hEq (m : ℕ) :
        (∫ ω in A, max ((F ω - w x) - M m ω - B ω) 0 ∂P) =
        (∫ ω in A, max (F ω - w x - M m ω -
          ((w C.toReal - w b) - (C.toReal - b)) -
          max X.c 0 * Occ ω) 0 ∂P) := by
      apply integral_congr_ae
      filter_upwards [] with ω
      congr 1
      dsimp only [B]
      ring
    have hEqFn : (fun m : ℕ =>
        ∫ ω in A, max ((F ω - w x) - M m ω - B ω) 0 ∂P) =
        (fun m : ℕ =>
        ∫ ω in A, max (F ω - w x - M m ω -
          ((w C.toReal - w b) - (C.toReal - b)) -
          max X.c 0 * Occ ω) 0 ∂P) :=
      funext hEq
    rw [hEqFn]
    exact hh
  have hAE := avram_gbB23_integrable_L1_positive_excess_to_ae_bound
    P A (fun ω => F ω - w x) N B M hBase hNIOn hBI hMInt
    hL1 hR
  have hBounded : ∀ᵐ ω ∂(P.restrict A),
      F ω - w x ≤ N ω + ((w C.toReal - w b) - (C.toReal - b)) + max X.c 0 * Occ ω := by
    apply hAE.mono
    intro ω hω
    calc
      F ω - w x ≤ N ω + B ω := hω
      _ = _ := by dsimp only [B]; ring
  exact hBounded
