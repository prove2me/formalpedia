-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_finitecap_jump_clipped_driver_mesh_expected_upper
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:59:21.887995+00:00
-- url     : https://prove2.me/submissions/b9ebf989-ac98-4d9e-9bd0-a62adb74a153
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Theorems.hex_12.hex_08.Thm_AvramDividend_Classical_avram_a07_original_finitecap_discounted_frozen_increment_expected_upper
import Theorems.hex_cf.hex_9c.Thm_AvramDividend_Classical_avram_a07_original_finitecap_frozen_discount_gap_L1

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal

noncomputable section
open Filter
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (hν : X.ν ≠ 0) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω))
    (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (n : ℕ) (hn : 0 < n) (τ : Ω → ℝ≥0)
    (hτeq : ∀ ω, τ ω = (min (ruinTime X x D ω) (n : ℝ≥0∞)).toNNReal)
    (hτmeas : Measurable (fun ω => (τ ω : ℝ)))
    (hτstop : IsStoppingTime 𝓕.rightCont (fun ω => (τ ω : WithTop ℝ≥0)))
    (hFinite : C ≠ ⊤) :
  let V : ℝ → ℝ := fun z => if z ≤ C.toReal then w z else w C.toReal + (z - C.toReal)
  let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
  let dPaid : ℝ≥0 → Ω → ℝ := fun t ω =>
    if t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω then rightLimit D t ω else D t ω
  let Y : ℝ≥0 → Ω → ℝ := fun t ω => x + X.X t ω - dPaid t ω
  let Δ : ℕ → ℝ≥0 := fun m => (n : ℝ≥0) / ((m : ℝ≥0) + 1)
  let g : ℕ → ℕ → Ω → ℝ≥0 := fun m i ω => min ((i : ℝ≥0) * Δ m) (τ ω)
  let cell : ℝ≥0 → ℝ≥0 → Ω → ℝ := fun s t ω =>
    (E t - E s) * V (Y t ω) +
      E s * (V (x + X.X t ω - dPaid s ω) - V (Y s ω))
  let Source : ℕ → Ω → ℝ := fun m ω => ∑ i ∈ Finset.range (m + 1),
    cell (g m i ω) (g m (i + 1) ω) ω
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
    (∫ ω, Source m ω ∂P) ≤ ε := by

  classical
  intro V E dPaid Y Δ g cell Source ε hε
  have hhalf : 0 < ε / 2 := by linarith
  obtain ⟨N₁, h₁⟩ := AvramDividend.Classical.avram_a07_original_finitecap_discounted_frozen_increment_expected_upper
    X hX hBV hν q hq w C hC hw0 hw_cont hw_neg hw_smooth hw_gen hw_grad x hx hxc D hD hw_nonneg hjump n hn τ hτeq hτmeas hτstop hFinite (ε / 2) hhalf
  obtain ⟨N₂, h₂⟩ := AvramDividend.Classical.avram_a07_original_finitecap_frozen_discount_gap_L1
    X hX hBV hν q hq w C hC hw0 hw_cont hw_neg hw_smooth hw_gen hw_grad x hx hxc D hD hw_nonneg hjump n hn τ hτeq hτmeas hτstop hFinite (ε / 2) hhalf
  refine ⟨max N₁ N₂, ?_⟩
  intro m hm
  have hf := h₁ m (le_trans (le_max_left _ _) hm)
  obtain ⟨hFi, hGi, hg⟩ := h₂ m (le_trans (le_max_right _ _) hm)
  let Frozen : Ω → ℝ := fun ω => ∑ i ∈ Finset.range (m + 1),
    (E (g m (i + 1) ω) * V (x + X.X (g m (i + 1) ω) ω -
      dPaid (g m i ω) ω) - E (g m i ω) * V (Y (g m i ω) ω))
  let Gap : Ω → ℝ := fun ω => Source m ω - Frozen ω
  change Integrable Frozen P at hFi
  change Integrable Gap P at hGi
  change (∫ ω, Frozen ω ∂P) ≤ ε / 2 at hf
  change (∫ ω, Gap ω ∂P) ≤ ε / 2 at hg
  have heq : Source m = fun ω => Frozen ω + Gap ω := by
    funext ω
    dsimp only [Gap]
    ring
  rw [heq, integral_add hFi hGi]
  linarith
