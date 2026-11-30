-- Prove2me | solution 1 for AvramDividend.BailOut.prop4_ii_verification
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:09:24.163285+00:00
-- url     : https://prove2.me/submissions/a274de3b-7f3e-473d-be02-833c06f6e17c

import Theorems.hex_00.hex_c1.Thm_AvramDividend_BailOut_bailout_verification

open MeasureTheory
open scoped NNReal ENNReal

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} (Lv : AvramDividend.BailOut.SpectrallyNegativeLevy P 𝓕)
    (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {φ : ℝ} (hφ : 1 < φ)
    (w : ℝ → ℝ) (hw : ContDiffOn ℝ 2 w (Set.Ici 0))
    (hext : ∀ x : ℝ, x ≤ 0 → w x = w 0 + φ * x)
    (hdom : ∀ x : ℝ, 0 < x →
      Integrable (fun y => w (x + y) - w x - (if |y| < 1 then deriv w x * y else 0))
        Lv.triplet.ν)
    (hHJB : ∀ x : ℝ, 0 < x →
      max (AvramDividend.BailOut.generator Lv.triplet w x - q * w x) (1 - deriv w x) = 0)
    (hslope : ∀ x : ℝ, 0 < x → deriv w x ≤ φ)
    (hslope_neg : ∀ x : ℝ, x < 0 → deriv w x = φ) :
    ∀ x : ℝ, 0 ≤ x → AvramDividend.BailOut.optimalValue Lv q φ x ≤ ((w x : ℝ) : EReal) := by
  intro x hx
  have hcont : Continuous w := by
    rw [continuous_iff_continuousAt]
    intro y
    have hR : ContinuousWithinAt w (Set.Ici 0) y ∨ y < 0 := by
      rcases le_or_gt 0 y with h | h
      · exact Or.inl (hw.continuousOn y h)
      · exact Or.inr h
    have hlin : ContinuousOn w (Set.Iic 0) := by
      have : ContinuousOn (fun z : ℝ => w 0 + φ * z) (Set.Iic 0) := by fun_prop
      exact this.congr (fun z hz => hext z hz)
    rcases lt_trichotomy y 0 with h | h | h
    · exact hlin.continuousAt (Iic_mem_nhds h)
    · subst h
      have h1 := hlin 0 (Set.mem_Iic.2 le_rfl)
      have h2 := hw.continuousOn 0 (Set.mem_Ici.2 le_rfl)
      have := h1.union h2
      rwa [Set.Iic_union_Ici, continuousWithinAt_univ] at this
    · exact (hw.continuousOn y h.le).continuousAt (Ici_mem_nhds h)
  have hC2 : ContDiffOn ℝ 2 w (Set.Ioi 0) := hw.mono Set.Ioi_subset_Ici_self
  have hsl : ∀ y : ℝ, 0 < y → 1 ≤ deriv w y ∧ deriv w y ≤ φ := by
    intro y hy
    refine ⟨?_, hslope y hy⟩
    have := le_max_right (AvramDividend.BailOut.generator Lv.triplet w y - q * w y) (1 - deriv w y)
    rw [hHJB y hy] at this; linarith
  have hgen : ∀ y : ℝ, 0 < y → AvramDividend.BailOut.generator Lv.triplet w y - q * w y ≤ 0 := by
    intro y hy
    have := le_max_left (AvramDividend.BailOut.generator Lv.triplet w y - q * w y) (1 - deriv w y)
    rwa [hHJB y hy] at this
  unfold AvramDividend.BailOut.optimalValue
  exact iSup_le fun π => AvramDividend.BailOut.bailout_verification Lv hL hq hφ w hcont hext hC2 hsl
    hdom hgen x hx π.1 π.2
