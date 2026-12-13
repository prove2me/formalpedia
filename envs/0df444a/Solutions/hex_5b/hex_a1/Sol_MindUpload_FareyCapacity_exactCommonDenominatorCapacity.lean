-- Prove2me | solution 1 for MindUpload.FareyCapacity.exactCommonDenominatorCapacity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T08:51:04.605402+00:00
-- url     : https://prove2.me/submissions/f51e8e96-4b26-463e-8e63-72ad93d3c562

import Mathlib

theorem solution (a b c d g N : ℤ)
    (hb : 0 < b) (hd : 0 < d) (hdet : b*c-a*d = 1) (hg : 0 ≤ g) :
    (∃ n x y : ℤ, 0 < n ∧ n ≤ N ∧ g ≤ y-x ∧ a*n < b*x ∧ d*y < c*n) ↔
      b+d+b*d*g ≤ N := by
  constructor
  · rintro ⟨n, x, y, hn, hnN, hgxy, h1, h2⟩
    have hbd : 0 < b * d := mul_pos hb hd
    have key : b + d + b*d*(y-x) ≤ n := by
      have e : d*(b*x - a*n) + b*(c*n - d*y) = n*(b*c-a*d) + b*d*(x-y) := by ring
      rw [hdet] at e
      nlinarith [mul_pos hbd hbd]
    have : b*d*g ≤ b*d*(y-x) := mul_le_mul_of_nonneg_left hgxy hbd.le
    linarith
  · intro h
    refine ⟨b+d+b*d*g, a+c+a*d*g, a+c+b*c*g, ?_, h, ?_, ?_, ?_⟩
    · have := mul_nonneg (mul_pos hb hd).le hg
      linarith
    · have : a+c+b*c*g-(a+c+a*d*g) = g*(b*c-a*d) := by ring
      rw [this, hdet]; simp
    · nlinarith
    · nlinarith
