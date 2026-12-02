-- Prove2me | solution 1 for Miyadera2026.simple_roots
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T17:08:31.85615+00:00
-- url     : https://prove2.me/submissions/0f1d1a54-f8b2-47b6-a807-1b3785cfa458

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.LinearCombination

namespace Miyadera2026

-- At a common root, t = x² satisfies 3t² - t + 1 = 0.
private theorem reducedSquare (t : ℂ) (ht : 3 * t ^ 2 - t + 1 = 0) :
    9 * (t * (4 * t - 2) ^ 2) = 32 - 44 * t := by
  linear_combination (48 * t - 32) * ht

private theorem discriminantIdentity (s : ℂ) :
    -27 * s ^ 4 + 148 * s ^ 2 - 400 =
      -(1936 / 9 : ℂ) * (3 * ((32 - 9 * s ^ 2) / 44) ^ 2 -
        (32 - 9 * s ^ 2) / 44 + 1) := by
  ring

private theorem commonRoot_iff (s : ℂ) :
    (∃ x : ℂ, x ^ 4 - x ^ 2 - s * x - 1 = 0 ∧ 4 * x ^ 3 - 2 * x - s = 0) ↔
      -27 * s ^ 4 + 148 * s ^ 2 - 400 = 0 := by
  constructor
  · rintro ⟨x, hf, hd⟩
    have hq : 3 * (x ^ 2) ^ 2 - x ^ 2 + 1 = 0 := by
      linear_combination x * hd - hf
    have hs : s = x * (4 * x ^ 2 - 2) := by linear_combination -hd
    have ht : (32 - 9 * s ^ 2) / 44 = x ^ 2 := by
      rw [hs]
      linear_combination -(1 / 44 : ℂ) * reducedSquare (x ^ 2) hq
    rw [discriminantIdentity, ht, hq, mul_zero]
  · intro h
    let t : ℂ := (32 - 9 * s ^ 2) / 44
    have hq : 3 * t ^ 2 - t + 1 = 0 := by
      rw [discriminantIdentity] at h
      exact (mul_eq_zero.mp h).resolve_left (by norm_num)
    have hrel : 44 * t = 32 - 9 * s ^ 2 := by dsimp [t]; ring
    have hs : (4 * t - 2) ^ 2 * t = s ^ 2 := by
      linear_combination (1 / 9 : ℂ) * (reducedSquare t hq - hrel)
    have hunit : 4 * t - 2 ≠ 0 := by
      intro hz
      have ht : t = 1 / 2 := by linear_combination (1 / 4 : ℂ) * hz
      rw [ht] at hq
      norm_num at hq
    let x : ℂ := s / (4 * t - 2)
    have hx : x * (4 * t - 2) = s := div_mul_cancel₀ _ hunit
    have hxt : x ^ 2 = t := by
      dsimp [x]
      rw [div_pow, div_eq_iff (pow_ne_zero _ hunit)]
      simpa [mul_comm] using hs.symm
    have hd : 4 * x ^ 3 - 2 * x - s = 0 := calc
      4 * x ^ 3 - 2 * x - s = x * (4 * x ^ 2 - 2) - s := by ring
      _ = 0 := by rw [hxt, hx, sub_self]
    refine ⟨x, ?_, hd⟩
    calc
      x ^ 4 - x ^ 2 - s * x - 1 = -(3 * (x ^ 2) ^ 2 - x ^ 2 + 1) := by
        linear_combination x * hd
      _ = 0 := by rw [hxt, hq, neg_zero]

-- The quadratic in s² fixes its real part and squared modulus.
private theorem discriminantRootBounds (s : ℂ)
    (h : -27 * s ^ 4 + 148 * s ^ 2 - 400 = 0) :
    s.re ^ 2 - s.im ^ 2 = 74 / 27 ∧ 3849 / 1000 < s.re ^ 2 + s.im ^ 2 := by
  let t := s ^ 2
  have ht : -27 * t ^ 2 + 148 * t - 400 = 0 := by
    dsimp [t]
    rwa [← pow_mul]
  have hre : -27 * (t.re ^ 2 - t.im ^ 2) + 148 * t.re - 400 = 0 := by
    have hr := congrArg Complex.re ht
    norm_num [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, pow_two] at hr
    linear_combination hr
  have him : (-54 * t.re + 148) * t.im = 0 := by
    have hi := congrArg Complex.im ht
    norm_num [Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      pow_two] at hi
    linear_combination hi
  have hne : t.im ≠ 0 := by
    intro hz
    rw [hz] at hre
    nlinarith only [hre, sq_nonneg (27 * t.re - 74)]
  have htRe : t.re = 74 / 27 := by
    have hlin := (mul_eq_zero.mp him).resolve_right hne
    linarith only [hlin]
  have htNorm : t.re ^ 2 + t.im ^ 2 = 400 / 27 := by
    rw [htRe] at hre ⊢
    nlinarith only [hre]
  have htRe' : t.re = s.re ^ 2 - s.im ^ 2 := by
    simp [t, pow_two, Complex.mul_re]
  have htIm : t.im = 2 * s.re * s.im := by
    simp only [t, pow_two, Complex.mul_im]
    ring
  have hsNorm : (s.re ^ 2 + s.im ^ 2) ^ 2 = 400 / 27 := by
    rw [htRe', htIm] at htNorm
    linear_combination htNorm
  refine ⟨htRe'.symm.trans htRe, ?_⟩
  by_contra! hle
  have hleSq := mul_nonneg (sub_nonneg.mpr hle)
    (show 0 ≤ 3849 / 1000 + (s.re ^ 2 + s.im ^ 2) by positivity)
  nlinarith only [hsNorm, hleSq]

private theorem sinhSq_strip (y : ℝ) (hy : |y| < 0.564) :
    Real.sinh y ^ 2 ≤ 707 / 2000 := by
  have hexp : Real.exp (0.564 : ℝ) ≤ 8789 / 5000 := by
    have h := Real.exp_bound' (x := (0.564 : ℝ)) (by norm_num) (by norm_num)
      (n := 5) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
    linarith only [h]
  have hInv := one_div_le_one_div_of_le (Real.exp_pos _) hexp
  have hsinh : Real.sinh (0.564 : ℝ) ≤ 1189 / 2000 := by
    rw [Real.sinh_eq, Real.exp_neg]
    norm_num at hexp hInv ⊢
    linarith only [hexp, hInv]
  have habs : |Real.sinh y| ≤ 1189 / 2000 := by
    rw [Real.abs_sinh]
    exact (Real.sinh_strictMono hy).le.trans hsinh
  have hb := mul_nonneg (sub_nonneg.mpr habs)
    (show 0 ≤ 1189 / 2000 + |Real.sinh y| by positivity)
  nlinarith only [hb, sq_abs (Real.sinh y)]

private theorem cos_strip (w : ℂ) (hw : |w.im| < 0.564) :
    -27 * (2 * Complex.cos w) ^ 4 + 148 * (2 * Complex.cos w) ^ 2 - 400 ≠ 0 := by
  let s : ℂ := 2 * Complex.cos w
  change -27 * s ^ 4 + 148 * s ^ 2 - 400 ≠ 0
  intro hz
  obtain ⟨hdiff, hsum⟩ := discriminantRootBounds s hz
  let k : ℝ := 707 / 2000
  have hk : Real.sinh w.im ^ 2 ≤ k := sinhSq_strip w.im hw
  have hcos : s = (2 : ℂ) *
      ((Real.cos w.re : ℂ) * (Real.cosh w.im : ℂ) -
        (Real.sin w.re : ℂ) * (Real.sinh w.im : ℂ) * Complex.I) := by
    dsimp [s]
    rw [Complex.cos_eq]
    simp only [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_cosh, Complex.ofReal_sinh]
  have hre : s.re = 2 * Real.cos w.re * Real.cosh w.im := by
    rw [hcos]
    norm_num [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.cos_ofReal_re, Complex.cosh_ofReal_re]
    ring
  have him : s.im = -(2 * Real.sin w.re * Real.sinh w.im) := by
    rw [hcos]
    norm_num [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.sin_ofReal_re, Complex.sinh_ofReal_re]
    ring
  -- The image of the strip lies in a fixed ellipse with squared semiaxes 4(1+k) and 4k.
  have hellipse : k * s.re ^ 2 + (1 + k) * s.im ^ 2 ≤ 4 * k * (1 + k) := calc
    _ = 4 * k * (Real.sinh w.im ^ 2 + 1) * Real.cos w.re ^ 2 +
        4 * (1 + k) * Real.sinh w.im ^ 2 * Real.sin w.re ^ 2 := by
      rw [hre, him, ← Real.cosh_sq]
      ring
    _ ≤ 4 * k * (k + 1) * Real.cos w.re ^ 2 + 4 * (1 + k) * k * Real.sin w.re ^ 2 := by
      dsimp [k] at hk ⊢
      gcongr
    _ = 4 * k * (1 + k) := by
      linear_combination (4 * k * (1 + k)) * Real.sin_sq_add_cos_sq w.re
  dsimp [k] at hellipse
  linarith only [hellipse, hdiff, hsum]

theorem _root_.solution :
    (∀ s : ℂ, (∃ x : ℂ, x ^ 4 - x ^ 2 - s * x - 1 = 0 ∧ 4 * x ^ 3 - 2 * x - s = 0) ↔
      -27 * s ^ 4 + 148 * s ^ 2 - 400 = 0) ∧
    ∀ w : ℂ, |w.im| < 0.564 → -27 * (2 * Complex.cos w) ^ 4 + 148 * (2 * Complex.cos w) ^ 2 - 400 ≠ 0 :=
  ⟨commonRoot_iff, cos_strip⟩

end Miyadera2026
