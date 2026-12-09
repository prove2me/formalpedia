-- Prove2me | solution 1 for Noba2021.Bridges.triplePositiveAverageLocalBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:10:15.236824+00:00
-- url     : https://prove2.me/submissions/72e102bf-072f-4bc0-af00-7bbcf7563b82

import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem solution (g : ℝ → ℝ) (x ε b C : ℝ) (hε : 0<ε) (hC : 0≤C)
    (h : ∀ y∈Icc x (x+6*ε), |g y-b|≤C)
    : let A (f : ℝ → ℝ) (y : ℝ) := (∫ s in ε..2*ε, f (y+s))/ε
    (∀ y∈Icc x (x+4*ε), IntervalIntegrable (fun s => g (y+s)) volume ε (2*ε)) →
    (∀ y∈Icc x (x+2*ε), IntervalIntegrable (fun s => A g (y+s)) volume ε (2*ε)) →
    IntervalIntegrable (fun s => A (A g) (x+s)) volume ε (2*ε) →
    |A (A (A g)) x-b|≤C := by
  dsimp only
  let A (f : ℝ → ℝ) (y : ℝ) := (∫ s in ε..2*ε, f (y+s))/ε
  have he : ε≤2*ε := by linarith
  have hOne (f : ℝ → ℝ) (y : ℝ)
      (hf : IntervalIntegrable (fun s => f (y+s)) volume ε (2*ε))
      (hb : ∀ s∈Icc ε (2*ε), |f (y+s)-b|≤C) :
      |A f y-b|≤C := by
    have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (C:=C) (a:=ε) (b:=2*ε) (f:=fun s => f (y+s)-b) (fun s hs => by
        rw [uIoc_of_le he] at hs
        simpa only [Real.norm_eq_abs] using hb s ⟨hs.1.le,hs.2⟩)
    rw [intervalIntegral.integral_sub hf intervalIntegrable_const,intervalIntegral.integral_const,
      smul_eq_mul,Real.norm_eq_abs,show 2*ε-ε=ε by ring,abs_of_pos hε] at H
    change |(∫ s in ε..2*ε, f (y+s))/ε-b|≤C
    rw [show (∫ s in ε..2*ε, f (y+s))/ε-b=
      ((∫ s in ε..2*ε, f (y+s))-ε*b)/ε by field_simp [hε.ne'],
      abs_div,abs_of_pos hε]
    exact (div_le_iff₀ hε).mpr (by simpa only [mul_comm] using H)
  intro hI hI₂ hI₃
  have hB (y : ℝ) (hy : y∈Icc x (x+4*ε)) : |A g y-b|≤C :=
    hOne g y (hI y hy) (fun s hs =>
      h _ ⟨by linarith [hy.1,hs.1],by linarith [hy.2,hs.2]⟩)
  have hB₂ (y : ℝ) (hy : y∈Icc x (x+2*ε)) : |A (A g) y-b|≤C :=
    hOne (A g) y (hI₂ y hy) (fun s hs =>
      hB _ ⟨by linarith [hy.1,hs.1],by linarith [hy.2,hs.2]⟩)
  exact hOne (A (A g)) x hI₃ (fun s hs =>
    hB₂ _ ⟨by linarith [hs.1],by linarith [hs.2]⟩)
