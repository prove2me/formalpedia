-- Prove2me | solution 1 for zetaFacts_rect_gtail_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T18:42:49.474521+00:00
-- url     : https://prove2.me/submissions/8aa3c506-0a78-499b-98bb-577ec9b21470

import Mathlib
import Theorems.hex_c5.hex_ff.Thm_Helfgott_zetaF_func_eq_book
import Theorems.hex_42.hex_11.Thm_Helfgott_G_tail_uniform_book
import Theorems.hex_10.hex_c0.Thm_zerosRectD_zetaF_zero_book

open Complex MeasureTheory Set Filter Metric
open scoped Real
open Helfgott

theorem fzeq : zetaF 1 = 1 ∧ Differentiable ℂ zetaF ∧
    (∀ w : ℂ, w ≠ 0 → w.re ≤ 1 / 4 → zetaF w = (w - 1) * (2 * (2 * π) ^ (-(1 - w)) *
      Complex.Gamma (1 - w) * Complex.sin (π * w / 2) * (zetaF (1 - w) / (-w)))) ∧
    (∀ s : ℂ, s.re = 0 → zetaF s ≠ 0) ∧
    (∀ s : ℂ, 1 ≤ s.re → zetaF s ≠ 0) ∧
    (∀ s : ℂ, s ≠ 1 → zetaF s = (s - 1) * riemannZeta s) := zetaF_func_eq_book

theorem zf_nz_strip {s : ℂ} (h1 : -1 < s.re) (h2 : s.re < 0) : zetaF s ≠ 0 := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at h2; simp at h2
  have hs1 : s ≠ 1 := by intro h; rw [h] at h2; simp at h2; linarith
  rw [fzeq.2.2.1 s hs0 (by linarith)]
  have hre1 : (1 - s).re = 1 - s.re := by simp
  refine mul_ne_zero (sub_ne_zero.2 hs1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    two_ne_zero ?_) ?_) ?_) (div_ne_zero (fzeq.2.2.2.2.1 (1 - s) (by rw [hre1]; linarith))
    (neg_ne_zero.2 hs0)))
  · rw [Complex.cpow_ne_zero_iff]; left
    exact mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
  · apply Complex.Gamma_ne_zero
    intro m hm
    have := congrArg Complex.re hm
    rw [hre1] at this; simp at this
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  · rw [Ne, Complex.sin_eq_zero_iff]
    rintro ⟨k, hk⟩
    have h := congrArg Complex.re hk
    simp at h
    have hk' : s.re = 2 * k := by
      have hp := Real.pi_pos
      field_simp at h
      nlinarith
    have hk1 : (k : ℝ) < 0 := by linarith
    have hk2 : -1 / 2 < (k : ℝ) := by linarith
    have hk3 : (k : ℤ) < 0 := by
      have h : (k : ℝ) < 0 := hk1
      exact_mod_cast h
    have hk4 : ((-1 : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith
    have hk5 : (-1 : ℤ) < (k : ℤ) := by exact_mod_cast hk4
    omega

theorem eq0_zerosIn {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c u : ℂ} {R r : ℝ}
    (hu : u ∈ zerosIn f c R r) : f u = 0 := by
  by_contra hfu
  have hmem : (divB f c R) u ≠ 0 := by
    simp only [zerosIn, Finset.mem_filter] at hu
    have hfin : Set.Finite ((MeromorphicOn.divisor f (Metric.closedBall c R)).support) :=
      (MeromorphicOn.divisor f (Metric.closedBall c R)).finiteSupport (isCompact_closedBall c R)
    have hs : u ∈ (MeromorphicOn.divisor f (Metric.closedBall c R)).support := by
      exact (Set.Finite.mem_toFinset hfin).1 hu.1
    simpa [divB, Function.mem_support] using hs
  by_cases hcR : u ∈ Metric.closedBall c R
  · have hd := MeromorphicOn.AnalyticOnNhd.divisor_apply
      (fun z _ => hf.analyticAt z : AnalyticOnNhd ℂ f (Metric.closedBall c R)) hcR
    have hd' : (divB f c R) u = 0 := by
      simp only [divB]
      rw [hd, (hf.analyticAt u).analyticOrderAt_eq_zero.2 hfu]
      simp
    exact hmem hd'
  · have h0 : (divB f c R) u = 0 :=
      Function.locallyFinsuppWithin.apply_eq_zero_of_notMem (D := divB f c R) (z := u) hcR
    exact hmem h0

theorem solution :
(zetaF 1 = 1 ∧ Differentiable ℂ zetaF ∧
    (∀ w : ℂ, w ≠ 0 → w.re ≤ 1 / 4 → zetaF w = (w - 1) * (2 * (2 * π) ^ (-(1 - w)) *
      Complex.Gamma (1 - w) * Complex.sin (π * w / 2) * (zetaF (1 - w) / (-w)))) ∧
    (∀ s : ℂ, s.re = 0 → zetaF s ≠ 0) ∧
    (∀ s : ℂ, 1 ≤ s.re → zetaF s ≠ 0) ∧
    (∀ s : ℂ, s ≠ 1 → zetaF s = (s - 1) * riemannZeta s)) ∧
    (∀ (T : ℝ) (u : ℂ), u ∈ zerosRectD zetaF T → zetaF u = 0) ∧
    (∀ {T : ℝ} {u : ℂ}, u ∈ zerosRectD zetaF T → u = 0 ∨ (0 < u.re ∧ u.re < 1)) ∧
    (∀ (s : ℂ) (δ : ℝ) (hs0 : -1 ≤ s.re) (hs1 : s.re ≤ 1),
      ‖Gr s δ 0‖ ≤ 112 * Real.exp (-(thetaD δ * |s.im|))) ∧
    (∀ (s : ℂ) (δ : ℝ) (hs0 : -1 ≤ s.re) (hs1 : s.re ≤ 1) {T0 : ℝ}
      (hT0 : max (10 * π * |δ|) 50 ≤ T0) (hτ : T0 ≤ |s.im|),
      ‖Gr s δ 0‖ ≤ EB T0 * Real.exp (-0.1398 * (|s.im| - T0)) +
        EA T0 δ * Real.exp (-1.93 * ((|s.im| - T0) / (π * |δ|)))) := by
  refine ⟨zetaF_func_eq_book, zerosRectD_zetaF_zero_book, ?_, G_tail_uniform_book⟩
  intro T u hu
  rw [zerosRectD, Finset.mem_filter] at hu
  obtain ⟨hzin, h1, h2, h3, h4⟩ := hu
  simp only [zT, wT, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, Complex.add_im, Complex.mul_im, Complex.I_im,
    zero_add, add_zero, Complex.ofReal_im] at h1 h2
  norm_num at h1 h2
  have hL : zetaF u = 0 := eq0_zerosIn fzeq.2.1 hzin
  refine Or.inr ⟨?_, ?_⟩
  · by_contra h
    push Not at h
    rcases lt_or_eq_of_le h with h' | h'
    · exact zf_nz_strip (by linarith) h' hL
    · exact fzeq.2.2.2.1 u h' hL
  · by_contra h
    push Not at h
    exact fzeq.2.2.2.2.1 u h hL
