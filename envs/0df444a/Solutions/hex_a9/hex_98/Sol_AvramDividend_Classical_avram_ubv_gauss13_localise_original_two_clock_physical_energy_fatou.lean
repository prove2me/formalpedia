-- Prove2me | solution 1 for AvramDividend.Classical.avram_ubv_gauss13_localise_original_two_clock_physical_energy_fatou
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-09T08:23:32.079273+00:00
-- url     : https://prove2.me/submissions/e4c28e7a-242b-4531-ac32-e8653226cf75

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory ProbabilityTheory Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hν : X.ν = 0)
    (τ ρ : Ω → ℝ≥0) (s t : ℕ → Ω → ℝ≥0)
    (hS : ∀ᵐ ω ∂P,
      Tendsto (fun n => X.X (s n ω) ω - (s n ω : ℝ) * X.c)
        atTop (𝓝 (X.X (τ ω) ω - (τ ω : ℝ) * X.c)))
    (hT : ∀ᵐ ω ∂P,
      Tendsto (fun n => X.X (t n ω) ω - (t n ω : ℝ) * X.c)
        atTop (𝓝 (X.X (ρ ω) ω - (ρ ω : ℝ) * X.c)))
    (hMeas : ∀ n, Measurable (fun ω : Ω =>
      ENNReal.ofReal (((X.X (t n ω) ω - (t n ω : ℝ) * X.c) -
        (X.X (s n ω) ω - (s n ω : ℝ) * X.c)) ^ 2))) :
    (∫⁻ ω, ENNReal.ofReal
      (((X.X (ρ ω) ω - (ρ ω : ℝ) * X.c) -
        (X.X (τ ω) ω - (τ ω : ℝ) * X.c)) ^ 2) ∂P) ≤
      Filter.liminf (fun n =>
        ∫⁻ ω, ENNReal.ofReal
          (((X.X (t n ω) ω - (t n ω : ℝ) * X.c) -
            (X.X (s n ω) ω - (s n ω : ℝ) * X.c)) ^ 2) ∂P)
      atTop := by
  let A : ℕ → Ω → ℝ := fun n ω => X.X (s n ω) ω - (s n ω : ℝ) * X.c
  let B : ℕ → Ω → ℝ := fun n ω => X.X (t n ω) ω - (t n ω : ℝ) * X.c
  let L : Ω → ℝ := fun ω => X.X (τ ω) ω - (τ ω : ℝ) * X.c
  let U : Ω → ℝ := fun ω => X.X (ρ ω) ω - (ρ ω : ℝ) * X.c
  let F : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal ((B n ω - A n ω) ^ 2)
  change (∫⁻ ω, ENNReal.ofReal ((U ω - L ω) ^ 2) ∂P) ≤
    Filter.liminf (fun n => ∫⁻ ω, F n ω ∂P) atTop
  have hFMeas (n : ℕ) : Measurable (F n) := hMeas n
  have hFlim : ∀ᵐ ω ∂P,
      Tendsto (fun n => F n ω) atTop
        (𝓝 (ENNReal.ofReal ((U ω - L ω) ^ 2))) := by
    filter_upwards [hS, hT] with ω hs ht
    have hSub : Tendsto (fun n => B n ω - A n ω) atTop
        (𝓝 (U ω - L ω)) := ht.sub hs
    have hSq := hSub.pow 2
    exact (ENNReal.continuous_ofReal.tendsto ((U ω - L ω) ^ 2)).comp hSq
  have hLeft : (fun ω => ENNReal.ofReal ((U ω - L ω) ^ 2)) =ᵐ[P]
      (fun ω => Filter.liminf (fun n => F n ω) atTop) := by
    filter_upwards [hFlim] with ω hω
    exact hω.liminf_eq.symm
  calc
    (∫⁻ ω, ENNReal.ofReal ((U ω - L ω) ^ 2) ∂P) =
        (∫⁻ ω, Filter.liminf (fun n => F n ω) atTop ∂P) :=
      lintegral_congr_ae hLeft
    _ ≤ Filter.liminf (fun n => ∫⁻ ω, F n ω ∂P) atTop :=
      lintegral_liminf_le (μ := P) (u := atTop) (f := F) hFMeas
