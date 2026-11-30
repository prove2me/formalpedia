-- Prove2me | solution 1 for AvramDividend.Classical.avram_p3_grid4_turn13_allcap_predictable_two_scale_grid_L1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-07T11:30:27.727985+00:00
-- url     : https://prove2.me/submissions/3481a5e8-7eb1-4fdd-b2c2-62dc3ee52b62

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_8e.hex_e1.Thm_AvramDividend_Classical_avram_bv_meas7_original_finite_physical_grid_increment_centered
import Theorems.hex_fc.hex_04.Thm_AvramDividend_Classical_avram_bv_meas7_allcap_full_predictable_compact_bands
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hBV : X.BoundedVariation)
    (x : ℝ) (C : ℝ≥0∞) (hC : 0 < C) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsAdmissibleLe X x C D)
    (w : ℝ → ℝ) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 1 w
      {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (q : ℝ) (hq : 0 ≤ q)
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (u : ℕ → ℕ → ℝ≥0) :
    ∃ a b : ℕ → ℝ,
      (∀ k, 0 < a k) ∧
      (∀ k, a k ≤ 2) ∧
      (∀ k, a k ≤ b k) ∧
      (∀ k, Icc (a k / 2) (b k) ⊆
        {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C}) ∧
      (∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
        ∃ N : ℕ, ∀ k ≥ N, y ∈ Icc (a k) (b k)) ∧
      (let K : ℕ → ℕ → Ω → ℝ := fun n k ω =>
        let M : ℝ≥0 → Ω → ℝ := fun S ω' =>
          let τ : Ω → ℝ≥0 := fun ω'' =>
            (min (ruinTime X x D ω'') (S : ℝ≥0∞)).toNNReal
          let E : Set (ℝ≥0 × Ω) := {p |
            (p.1 : ℝ≥0∞) ≤ (τ p.2 : ℝ≥0∞) ∧
            Function.leftLim
              (fun s : ℝ≥0 => x + X.X s p.2 - rightLimit D s p.2) p.1 ∈ Icc (a k) (b k)}
          let G : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
            if p.1 ∈ E ∧ p.2 < 0 then
              Real.exp (-(q * (p.1.1 : ℝ))) *
              (w (Function.leftLim
                (fun s : ℝ≥0 => x + X.X s p.1.2 - rightLimit D s p.1.2) p.1.1 + p.2) -
               w (Function.leftLim
                (fun s : ℝ≥0 => x + X.X s p.1.2 - rightLimit D s p.1.2) p.1.1))
            else 0
          let H : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
            if (p.1.1 : ℝ≥0∞) ≤ (τ p.1.2 : ℝ≥0∞) then G p else 0
          let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω'' =>
            ((Measure.count.restrict
              {v : ℝ≥0 | 0 < v ∧
                X.X v ω'' - Function.leftLim (fun z : ℝ≥0 => X.X z ω'') v ≠ 0}).map
              (fun v : ℝ≥0 => (v,
                X.X v ω'' - Function.leftLim (fun z : ℝ≥0 => X.X z ω'') v)))
          (∫ p, H ((p.1, ω'), p.2) ∂(NX ω')) -
          (∫ t, ∫ z, H ((t, ω'), z) ∂(X.ν.restrict (Iio (0 : ℝ)))
            ∂(((volume : Measure ℝ).restrict (Icc 0 (S : ℝ))).map Real.toNNReal))
        Finset.sum (Finset.range (n + 1)) (fun i => M (u n (i + 1)) ω - M (u n i) ω)
      ∀ n k, Integrable (K n k) P ∧ (∫ ω, K n k ω ∂P) = 0) := by
  obtain ⟨a, b, ha, ha2, hab, hBand, hExh⟩ :=
    avram_bv_meas7_allcap_full_predictable_compact_bands C hC
  refine ⟨a, b, ha, ha2, hab, hBand, hExh, ?_⟩
  intro K n k
  exact avram_bv_meas7_original_finite_physical_grid_increment_centered
    X hBV x C D hD w hw_cont hw_neg hw_smooth q hq hw_gen
    a b ha ha2 hab hBand k (n + 1) (u n)
