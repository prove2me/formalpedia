-- Prove2me | solution 1 for zetaF_zero_free_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-10T00:42:23.345624+00:00
-- url     : https://prove2.me/submissions/e255fc04-3a68-4fd9-9c8a-b2c787ba9b6e

import Mathlib
import Theorems.hex_56.hex_e3.Thm_zetaFacts_rect_gtail_book

open Complex Metric
open scoped Real

abbrev C1 := zetaFacts_rect_gtail_book

theorem zfree_right {s : ℂ} (hs : 1 < s.re) : Helfgott.zetaF s ≠ 0 := by
  have hne : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
  rw [C1.1.2.2.2.2.2 s hne]
  exact mul_ne_zero (sub_ne_zero.2 hne) (riemannZeta_ne_zero_of_one_lt_re hs)

theorem zfree_strip {s : ℂ} (h1 : -1 < s.re) (h2 : s.re < 0) : Helfgott.zetaF s ≠ 0 := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at h2; simp at h2
  have hs1 : s ≠ 1 := by intro h; rw [h] at h2; simp at h2; linarith
  rw [C1.1.2.2.1 s hs0 (by linarith)]
  have hre1 : (1 - s).re = 1 - s.re := by simp
  refine mul_ne_zero (sub_ne_zero.2 hs1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    two_ne_zero ?_) ?_) ?_) (div_ne_zero (zfree_right (by rw [hre1]; linarith)) (neg_ne_zero.2 hs0)))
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
    have : k < 0 := by exact_mod_cast hk1
    have : -1 < k := by
      have : (-1 : ℝ) < k := by linarith
      exact_mod_cast this
    omega


theorem solution :
    (∀ s : ℂ, 1 < s.re → Helfgott.zetaF s ≠ 0) ∧
    (∀ s : ℂ, -1 < s.re → s.re < 0 → Helfgott.zetaF s ≠ 0) :=
  ⟨fun s hs => zfree_right hs, fun s h1 h2 => zfree_strip h1 h2⟩
