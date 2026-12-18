-- Prove2me | solution 1 for AuctionsExperiments.lemma_A_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:07:07.64369+00:00
-- url     : https://prove2.me/submissions/b61c8aca-0620-4b3a-a971-6ca1c037c110

import Mathlib
import Definitions.hex_56.hex_0e.Def_AuctionsExperiments_Affiliation

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open AuctionsExperiments

theorem solution (d : ℕ) (X : Set (Fin d → ℝ)) (hX : MeasurableSet X)
    (ν : Measure (Fin d → ℝ)) [SigmaFinite ν] (g : ℝ → (Fin d → ℝ) → ℝ≥0∞)
    (hg : Measurable (fun z : ℝ × (Fin d → ℝ) => g z.1 z.2))
    (hgX : ∀ (θ : ℝ) (x : Fin d → ℝ), x ∉ X → g θ x = 0)
    (haff : ∀ (θ θ' : ℝ) (x x' : Fin d → ℝ),
      g θ x * g θ' x' ≤ g (max θ θ') (x ⊔ x') * g (min θ θ') (x ⊓ x'))
    (H L : Set (Fin d → ℝ)) (hH : MeasurableSet H) (hL : MeasurableSet L) (hHX : H ⊆ X)
    (hLX : L ⊆ X) (hHL : ∀ h ∈ H, ∀ l ∈ L, l ≤ h) (θ : ℝ)
    (hθ : 0 < ∫⁻ x, g θ x ∂ν ∧ ∫⁻ x, g θ x ∂ν < ⊤)
    (hpos : 0 < (condMeasure ν g θ H).toReal - (condMeasure ν g θ L).toReal) :
    ∀ θ' : ℝ, θ < θ' → 0 < ∫⁻ x, g θ' x ∂ν → ∫⁻ x, g θ' x ∂ν < ⊤ →
      0 ≤ (condMeasure ν g θ' H).toReal - (condMeasure ν g θ' L).toReal := by
  intro θ' hlt h0' hfin'
  have hgm : ∀ t : ℝ, Measurable (g t) := fun t =>
    hg.comp (measurable_const.prodMk measurable_id)
  set W : ℝ → Set (Fin d → ℝ) → ℝ≥0∞ := fun t A => ∫⁻ x in A, g t x ∂ν with hW
  -- pointwise affiliation inequality
  have hpt : ∀ h ∈ H, ∀ l ∈ L, g θ h * g θ' l ≤ g θ' h * g θ l := by
    intro h hh l hl
    have := haff θ θ' h l
    rwa [max_eq_right hlt.le, min_eq_left hlt.le, sup_eq_left.mpr (hHL h hh l hl),
      inf_eq_right.mpr (hHL h hh l hl)] at this
  -- integrated
  have hint : W θ H * W θ' L ≤ W θ' H * W θ L := by
    simp only [hW]
    rw [← lintegral_mul_const _ (hgm θ), ← lintegral_mul_const _ (hgm θ')]
    apply setLIntegral_mono' hH
    intro h hh
    rw [← lintegral_const_mul _ (hgm θ'), ← lintegral_const_mul _ (hgm θ)]
    exact setLIntegral_mono' hL fun l hl => hpt h hh l hl
  have hcm : ∀ t A, MeasurableSet A → condMeasure ν g t A = (∫⁻ x, g t x ∂ν)⁻¹ * W t A := by
    intro t A hA
    simp only [condMeasure, Measure.smul_apply, withDensity_apply _ hA, smul_eq_mul, hW]
  have hWle : ∀ t A, W t A ≤ ∫⁻ x, g t x ∂ν := fun t A => setLIntegral_le_lintegral _ _
  have hfinW : ∀ t A, ∫⁻ x, g t x ∂ν < ⊤ → W t A ≠ ⊤ := fun t A ht =>
    ne_top_of_le_ne_top ht.ne (hWle t A)
  set c := ∫⁻ x, g θ x ∂ν
  set c' := ∫⁻ x, g θ' x ∂ν
  have hcinv : c⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hθ.1.ne'
  have hcinv' : c'⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr h0'.ne'
  rw [hcm θ H hH, hcm θ L hL] at hpos
  rw [hcm θ' H hH, hcm θ' L hL]
  have hWθH := hfinW θ H hθ.2
  have hWθL := hfinW θ L hθ.2
  have hWθ'H := hfinW θ' H hfin'
  have hWθ'L := hfinW θ' L hfin'
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at hpos ⊢
  have hr : (W θ H).toReal * (W θ' L).toReal ≤ (W θ' H).toReal * (W θ L).toReal := by
    rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hWθ'H hWθL) hint
  have hc : 0 < c⁻¹.toReal := ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hθ.2.ne) hcinv
  have hc' : 0 < c'⁻¹.toReal := ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hfin'.ne) hcinv'
  have hpos' : (W θ L).toReal < (W θ H).toReal := by
    rw [← mul_sub] at hpos
    have := (pos_iff_pos_of_mul_pos hpos).mp hc
    linarith
  rw [← mul_sub]
  apply mul_nonneg hc'.le
  by_contra hneg
  push Not at hneg
  have h1 : 0 ≤ (W θ' H).toReal := ENNReal.toReal_nonneg
  have h2 : 0 ≤ (W θ L).toReal := ENNReal.toReal_nonneg
  nlinarith
