-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_source_corrected_cost_identity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T10:24:21.691894+00:00
-- url     : https://prove2.me/submissions/b1d1619b-84c4-4f13-aeed-d62938cda1a4

import Mathlib
import Theorems.hex_02.hex_cb.Thm_AvramDividend_Classical_avram_locmoll_band_grid_corrected_value_cost
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (x q : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (θ : ℝ≥0) (f : ℝ → ℝ)
    (v : ℕ → ℝ≥0) (N : ℕ) (hv : Monotone v) (h0 : v 0 = 0) (hN : v N = θ) :
    let Y : ℝ≥0 → ℝ := fun r => x + X.X r ω - rightLimit D r ω
    let B : ℝ≥0 → ℝ := fun r =>
      if r = θ ∧ ¬ (r = 0 ∨ (r : ℝ≥0∞) < ruinTime X x D ω)
      then riskProcess X x D r ω else Y r
    let E : ℝ≥0 → ℝ := fun r => Real.exp (-(q * (r : ℝ)))
    let Z : ℕ → ℝ := fun i => x + X.X (v (i+1)) ω - rightLimit D (v i) ω
    let S : ℝ := ∑ i ∈ Finset.range N,
      ((E (v (i+1)) - E (v i)) * f (Y (v i)) + E (v (i+1)) * (f (Z i) - f (Y (v i))))
    let Cost : ℝ := ∑ i ∈ Finset.range N,
      if v i < v (i+1) then E (v (i+1)) * (f (Z i) - f (B (v (i+1)))) else 0
    S = E θ * f (B θ) - E 0 * f (Y 0) + Cost := by 
  classical
  intro Y B E Z S Cost
  let W : ℕ → ℝ := fun i => E (v i) * f (Y (v i))
  have htel : ∀ j : ℕ, (∑ i ∈ Finset.range j, (W (i+1) - W i)) = W j - W 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ,ih]; ring
  have hS : S = W N - W 0 + ∑ i ∈ Finset.range N,
      E (v (i+1)) * (f (Z i) - f (Y (v (i+1)))) := by
    rw [← htel,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [W,S]
    ring
  have hC := avram_locmoll_band_grid_corrected_value_cost X x q D hD ω θ f v N hv h0 hN
  change Cost = (∑ i ∈ Finset.range N, E (v (i+1)) * (f (Z i) - f (Y (v (i+1))))) -
    (if θ = 0 ∨ (θ : ℝ≥0∞) < ruinTime X x D ω then 0 else
      E θ * (f (riskProcess X x D θ ω) - f (Y θ))) at hC
  rw [hS]
  dsimp [W]
  rw [h0,hN]
  by_cases hp : θ = 0 ∨ (θ : ℝ≥0∞) < ruinTime X x D ω
  · rw [if_pos hp] at hC
    have hB : B θ = Y θ := by dsimp [B]; rw [if_neg (fun h => h.2 hp)]
    rw [hB]
    linarith
  · rw [if_neg hp] at hC
    have hB : B θ = riskProcess X x D θ ω := by dsimp [B]; rw [if_pos ⟨rfl,hp⟩]
    rw [hB]
    linarith
