-- Prove2me | solution 1 for MagicSquareSquares.magic_square_center
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T17:04:31.713423+00:00
-- url     : https://prove2.me/submissions/5cec441c-9747-4ebf-bbd3-4ac4da3393b4

import Mathlib

open BigOperators
theorem solution (m : Fin 3 → Fin 3 → ℕ) (t : ℕ)
    (hrows : ∀ i, ∑ j, m i j = t) (hcols : ∀ j, ∑ i, m i j = t)
    (hdiag1 : m 0 0 + m 1 1 + m 2 2 = t) (hdiag2 : m 0 2 + m 1 1 + m 2 0 = t) :
    3 * m 1 1 = t := by
  have r0 := hrows 0
  have r1 := hrows 1
  have r2 := hrows 2
  have c1 := hcols 1
  simp only [Fin.sum_univ_three] at r0 r1 r2 c1
  omega
