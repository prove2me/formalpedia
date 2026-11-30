-- Prove2me | solution 1 for AvramDividend.Classical.avram_coord9_uniform_B_zero_nonintegrable_of_ae_bv_jump_path
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-07T19:28:46.098786+00:00
-- url     : https://prove2.me/submissions/6b38ec21-1aa7-4c45-98dc-88ce517bc492

import Mathlib
import Theorems.hex_e4.hex_e4.Thm_AvramDividend_Classical_avram_coord9_bv_original_clock_correction_zero_of_jump_path
import Theorems.hex_eb.hex_58.Thm_AvramDividend_Classical_avram_coord9_uniform_zero_row_B_nonintegrable_of_source_cell
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open Classical MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (q T x : ℝ) (hT : 0 < T)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (D : ℝ≥0 → Ω → ℝ)
    (hruin : ∀ ω, (0 : ℝ≥0∞) < ruinTime X x D ω)
    (hpositive : ∀ ω, 0 < x - rightLimit D 0 ω)
    (hcap : ∀ ω, ENNReal.ofReal (x - rightLimit D 0 ω) < C)
    (hmeas : AEStronglyMeasurable (fun ω =>
      X.generator w (x - rightLimit D 0 ω) -
        q * w (x - rightLimit D 0 ω)) P)
    (hnonint : ¬ Integrable (fun ω =>
      X.generator w (x - rightLimit D 0 ω) -
        q * w (x - rightLimit D 0 ω)) P)
    (u : ℕ → ℕ → ℝ≥0) (B : ℕ → Ω → ℝ) (K : Ω → ℝ)
    (hpath : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ((t : ℝ) * X.drift - X.X t ω) =
        ∑' v : ℝ≥0, if 0 < v ∧ v ≤ t then
          Function.leftLim (fun z : ℝ≥0 => X.X z ω) v - X.X v ω
        else 0)
    (hK_def : ∀ ω, K ω =
      (let Z : ℕ → ℝ := fun i => Function.leftLim
         (fun t : ℝ≥0 => x + X.X t ω - rightLimit D t ω) (u 0 i)
       let J : ℝ≥0 → ℝ := fun t =>
         ∑' v : ℝ≥0, if 0 < v ∧ v ≤ t then
           Function.leftLim (fun z : ℝ≥0 => X.X z ω) v - X.X v ω
         else 0
       let R : ℝ≥0 → ℝ := fun t =>
         ((t : ℝ) * X.drift - X.X t ω) - J t
       ∑ i ∈ Finset.range (0 + 1),
         (if (u 0 i : ℝ≥0∞) < ruinTime X x D ω ∧
               0 < Z i ∧ ENNReal.ofReal (Z i) < C then
            Real.exp (-(q * (u 0 i : ℝ))) * deriv w (Z i)
          else 0) * (R (u 0 i) - R (u 0 (i + 1)))))
    (hB0 : ∀ ω, B 0 ω =
      (let Z := Function.leftLim
        (fun t : ℝ≥0 => x + X.X t ω - rightLimit D t ω) 0
       if (0 : ℝ≥0∞) < ruinTime X x D ω ∧
           0 < Z ∧ ENNReal.ofReal Z < C then
         Real.exp (-(q * (0 : ℝ))) *
           (X.generator w Z - q * w Z) * (T / 2)
       else 0) + K ω) :
    ¬ Integrable (B 0) P := by
  have hKzero : K =ᵐ[P] (fun _ => (0 : ℝ)) := by
    filter_upwards [hpath] with ω hω
    rw [hK_def ω]
    simpa using (avram_coord9_bv_original_clock_correction_zero_of_jump_path
      X ω q x w C D u
      (fun i => Function.leftLim
        (fun t : ℝ≥0 => x + X.X t ω - rightLimit D t ω) (u 0 i))
      hω 0)
  have hKint : Integrable K P := by
    have hintzero : Integrable (fun _ : Ω => (0 : ℝ)) P := by simp
    exact hintzero.congr hKzero.symm
  exact avram_coord9_uniform_zero_row_B_nonintegrable_of_source_cell
    X q T x hT w C D hruin hpositive hcap hmeas hnonint B K hB0 hKint
