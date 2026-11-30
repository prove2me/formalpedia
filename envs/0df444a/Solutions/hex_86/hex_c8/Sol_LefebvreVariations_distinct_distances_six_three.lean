-- Prove2me | solution 1 for LefebvreVariations.distinct_distances_six_three
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T16:49:29.43106+00:00
-- url     : https://prove2.me/submissions/451631dc-1d61-48c3-9630-a1f5cd9400a1

import Mathlib


/-- Expanded 3×3 determinant. -/
def sdDet3 (A B C D E F G H I : ℝ) : ℝ := A * (E * I - F * H) - B * (D * I - F * G) + C * (D * H - E * G)

/-- Rank ≤ 2 of the Gram matrix of four vectors in the plane, written in squared distances. -/
lemma sd_gram (x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 : ℝ) :
    8 * sdDet3 ((x0 - x1) ^ 2 + (y0 - y1) ^ 2)
      ((((x0 - x1) ^ 2 + (y0 - y1) ^ 2) + ((x0 - x2) ^ 2 + (y0 - y2) ^ 2) - ((x1 - x2) ^ 2 + (y1 - y2) ^ 2)) / 2)
      ((((x0 - x1) ^ 2 + (y0 - y1) ^ 2) + ((x4 - x0) ^ 2 + (y4 - y0) ^ 2) - ((x4 - x1) ^ 2 + (y4 - y1) ^ 2)) / 2)
      ((((x0 - x1) ^ 2 + (y0 - y1) ^ 2) + ((x0 - x2) ^ 2 + (y0 - y2) ^ 2) - ((x1 - x2) ^ 2 + (y1 - y2) ^ 2)) / 2)
      ((x0 - x2) ^ 2 + (y0 - y2) ^ 2)
      ((((x0 - x2) ^ 2 + (y0 - y2) ^ 2) + ((x4 - x0) ^ 2 + (y4 - y0) ^ 2) - ((x4 - x2) ^ 2 + (y4 - y2) ^ 2)) / 2)
      ((((x0 - x1) ^ 2 + (y0 - y1) ^ 2) + ((x3 - x0) ^ 2 + (y3 - y0) ^ 2) - ((x3 - x1) ^ 2 + (y3 - y1) ^ 2)) / 2)
      ((((x0 - x2) ^ 2 + (y0 - y2) ^ 2) + ((x3 - x0) ^ 2 + (y3 - y0) ^ 2) - ((x3 - x2) ^ 2 + (y3 - y2) ^ 2)) / 2)
      ((((x3 - x0) ^ 2 + (y3 - y0) ^ 2) + ((x4 - x0) ^ 2 + (y4 - y0) ^ 2) - ((x3 - x4) ^ 2 + (y3 - y4) ^ 2)) / 2) = 0 := by
  unfold sdDet3; ring

/-- The 128 distance patterns of two extra points around an equilateral triangle are all
inconsistent with the Gram rank condition. -/
lemma sd_alg (s t a0 a1 a2 b0 b1 b2 d : ℝ) (hs : 0 < s) (ht : 0 < t)
    (ha0 : a0 = s ∨ a0 = t) (ha1 : a1 = s ∨ a1 = t) (ha2 : a2 = s ∨ a2 = t)
    (hb0 : b0 = s ∨ b0 = t) (hb1 : b1 = s ∨ b1 = t) (hb2 : b2 = s ∨ b2 = t)
    (hd : d = s ∨ d = t) (z1 z2 : ℝ) (hz1 : z1 = 0) (hz2 : z2 = 0)
    (E1 : 8 * sdDet3 s ((s + s - s) / 2) ((s + a0 - a1) / 2) ((s + s - s) / 2) s ((s + a0 - a2) / 2)
      ((s + a0 - a1) / 2) ((s + a0 - a2) / 2) ((a0 + a0 - z1) / 2) = 0)
    (E2 : 8 * sdDet3 s ((s + s - s) / 2) ((s + b0 - b1) / 2) ((s + s - s) / 2) s ((s + b0 - b2) / 2)
      ((s + b0 - b1) / 2) ((s + b0 - b2) / 2) ((b0 + b0 - z2) / 2) = 0)
    (E3 : 8 * sdDet3 s ((s + s - s) / 2) ((s + b0 - b1) / 2) ((s + s - s) / 2) s ((s + b0 - b2) / 2)
      ((s + a0 - a1) / 2) ((s + a0 - a2) / 2) ((a0 + b0 - d) / 2) = 0) : False := by
  subst hz1 hz2
  unfold sdDet3 at E1 E2 E3
  rcases ha0 with h | h <;> simp only [h] at E1 E2 E3 <;>
  rcases ha1 with h | h <;> simp only [h] at E1 E2 E3 <;>
  rcases ha2 with h | h <;> simp only [h] at E1 E2 E3 <;>
  rcases hb0 with h | h <;> simp only [h] at E1 E2 E3 <;>
  rcases hb1 with h | h <;> simp only [h] at E1 E2 E3 <;>
  rcases hb2 with h | h <;> simp only [h] at E1 E2 E3 <;>
  rcases hd with h | h <;> simp only [h] at E1 E2 E3
  · exact (by positivity : s ^ 3 * t ^ 0 ≠ 0) (by linear_combination (1/4) * E1)
  · exact (by positivity : s ^ 2 * t ^ 1 ≠ 0) (by linear_combination (1/3) * E1 + (-1/3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-1/2) * E2 + (3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (9/8) * E1 + (-1/2) * E2 + (-3/2) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-1/2) * E2 + (3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (9/8) * E1 + (-1/2) * E2 + (-3/2) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (1/4) * E1 + (-1/2) * E2 + (2) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (7/4) * E1 + (-1/2) * E2 + (-4) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-1/2) * E2 + (3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (9/8) * E1 + (-1/2) * E2 + (-3/2) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (1/4) * E1 + (-1/2) * E2 + (2) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (7/4) * E1 + (-1/2) * E2 + (-4) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (1/4) * E1 + (-1/2) * E2 + (2) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (7/4) * E1 + (-1/2) * E2 + (-4) * E3)
  · exact (by positivity : s ^ 2 * t ^ 1 ≠ 0) (by linear_combination (1/12) * E1 + (1/6) * E2)
  · exact (by positivity : s ^ 2 * t ^ 1 ≠ 0) (by linear_combination (1/12) * E1 + (1/6) * E2)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-1/2) * E1 + (3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-1/2) * E1 + (9/8) * E2 + (-3/2) * E3)
  · exact (by positivity : s ^ 3 * t ^ 0 ≠ 0) (by linear_combination (1/3) * E1 + (-1/3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (1/2) * E1 + (-1) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (1) * E3)
  · exact (by positivity : s ^ 3 * t ^ 0 ≠ 0) (by linear_combination (1/6) * E1 + (1/3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-7/2) * E1 + (9/2) * E2 + (-3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (1) * E1 + (-3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (1) * E3)
  · exact (by positivity : s ^ 3 * t ^ 0 ≠ 0) (by linear_combination (1/6) * E1 + (1/3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-7/2) * E1 + (9/2) * E2 + (-3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (1) * E1 + (-3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (1/10) * E1 + (3/5) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-4/5) * E1 + (9/10) * E2 + (3/5) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-1/2) * E1 + (9/10) * E2 + (-3/5) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-1/2) * E1 + (3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-1/2) * E1 + (3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-1/2) * E1 + (9/8) * E2 + (-3/2) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (1) * E3)
  · exact (by positivity : s ^ 3 * t ^ 0 ≠ 0) (by linear_combination (1/6) * E1 + (1/3) * E3)
  · exact (by positivity : s ^ 3 * t ^ 0 ≠ 0) (by linear_combination (1/3) * E1 + (-1/3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (1/2) * E1 + (-1) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-7/2) * E1 + (9/2) * E2 + (-3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (1) * E1 + (-3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (1) * E3)
  · exact (by positivity : s ^ 3 * t ^ 0 ≠ 0) (by linear_combination (1/6) * E1 + (1/3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (1/10) * E1 + (3/5) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-4/5) * E1 + (9/10) * E2 + (3/5) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-7/2) * E1 + (9/2) * E2 + (-3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (1) * E1 + (-3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-1/2) * E1 + (9/10) * E2 + (-3/5) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-1/2) * E1 + (3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-1/2) * E1 + (1/4) * E2 + (2) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-1/2) * E1 + (7/4) * E2 + (-4) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (9/2) * E1 + (-7/2) * E2 + (-3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (1) * E2 + (-3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (9/2) * E1 + (-7/2) * E2 + (-3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (1) * E2 + (-3) * E3)
  · exact (by positivity : s ^ 3 * t ^ 0 ≠ 0) (by linear_combination (1/3) * E1 + (-1/3) * E3)
  · exact (by positivity : s ^ 2 * t ^ 1 ≠ 0) (by linear_combination (1/3) * E1 + (-1/3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (1/10) * E2 + (3/5) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (9/10) * E1 + (-4/5) * E2 + (3/5) * E3)
  · exact (by positivity : s ^ 1 * t ^ 3 ≠ 0) (by linear_combination (2*s/9 - t/9) * E1 + (-2*s/9 + 7*t/9) * E3)
  · exact (by positivity : s ^ 2 * t ^ 1 ≠ 0) (by linear_combination (1/6) * E1 + (1/3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 3 ≠ 0) (by linear_combination (2*s/9 - t/9) * E1 + (-2*s/9 + 7*t/9) * E3)
  · exact (by positivity : s ^ 2 * t ^ 1 ≠ 0) (by linear_combination (1/6) * E1 + (1/3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-1/2) * E1 + (11/14) * E2 + (-1/7) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-1/2) * E1 + (1) * E2 + (-1) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-1/2) * E1 + (3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-1/2) * E1 + (9/8) * E2 + (-3/2) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (1) * E3)
  · exact (by positivity : s ^ 3 * t ^ 0 ≠ 0) (by linear_combination (1/6) * E1 + (1/3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (1) * E3)
  · exact (by positivity : s ^ 3 * t ^ 0 ≠ 0) (by linear_combination (1/6) * E1 + (1/3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (1/10) * E1 + (3/5) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-4/5) * E1 + (9/10) * E2 + (3/5) * E3)
  · exact (by positivity : s ^ 3 * t ^ 0 ≠ 0) (by linear_combination (1/3) * E1 + (-1/3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (1/2) * E1 + (-1) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-7/2) * E1 + (9/2) * E2 + (-3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (1) * E1 + (-3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-7/2) * E1 + (9/2) * E2 + (-3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (1) * E1 + (-3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-1/2) * E1 + (9/10) * E2 + (-3/5) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-1/2) * E1 + (3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-1/2) * E1 + (1/4) * E2 + (2) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-1/2) * E1 + (7/4) * E2 + (-4) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (9/2) * E1 + (-7/2) * E2 + (-3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (1) * E2 + (-3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (1/10) * E2 + (3/5) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (9/10) * E1 + (-4/5) * E2 + (3/5) * E3)
  · exact (by positivity : s ^ 1 * t ^ 3 ≠ 0) (by linear_combination (2*s/9 - t/9) * E1 + (-2*s/9 + 7*t/9) * E3)
  · exact (by positivity : s ^ 2 * t ^ 1 ≠ 0) (by linear_combination (1/6) * E1 + (1/3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (9/2) * E1 + (-7/2) * E2 + (-3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (1) * E2 + (-3) * E3)
  · exact (by positivity : s ^ 3 * t ^ 0 ≠ 0) (by linear_combination (1/3) * E1 + (-1/3) * E3)
  · exact (by positivity : s ^ 2 * t ^ 1 ≠ 0) (by linear_combination (1/3) * E1 + (-1/3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 3 ≠ 0) (by linear_combination (2*s/9 - t/9) * E1 + (-2*s/9 + 7*t/9) * E3)
  · exact (by positivity : s ^ 2 * t ^ 1 ≠ 0) (by linear_combination (1/6) * E1 + (1/3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-1/2) * E1 + (11/14) * E2 + (-1/7) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-1/2) * E1 + (1) * E2 + (-1) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-1/2) * E1 + (1/4) * E2 + (2) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-1/2) * E1 + (7/4) * E2 + (-4) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (1/10) * E2 + (3/5) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (9/10) * E1 + (-4/5) * E2 + (3/5) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (9/2) * E1 + (-7/2) * E2 + (-3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (1) * E2 + (-3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 3 ≠ 0) (by linear_combination (2*s/9 - t/9) * E1 + (-2*s/9 + 7*t/9) * E3)
  · exact (by positivity : s ^ 2 * t ^ 1 ≠ 0) (by linear_combination (1/6) * E1 + (1/3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (9/2) * E1 + (-7/2) * E2 + (-3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (1) * E2 + (-3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 3 ≠ 0) (by linear_combination (2*s/9 - t/9) * E1 + (-2*s/9 + 7*t/9) * E3)
  · exact (by positivity : s ^ 2 * t ^ 1 ≠ 0) (by linear_combination (1/6) * E1 + (1/3) * E3)
  · exact (by positivity : s ^ 3 * t ^ 0 ≠ 0) (by linear_combination (1/3) * E1 + (-1/3) * E3)
  · exact (by positivity : s ^ 2 * t ^ 1 ≠ 0) (by linear_combination (1/3) * E1 + (-1/3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-1/2) * E1 + (11/14) * E2 + (-1/7) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-1/2) * E1 + (1) * E2 + (-1) * E3)
  · exact (by positivity : s ^ 2 * t ^ 1 ≠ 0) (by linear_combination (1/6) * E1 + (1/12) * E2)
  · exact (by positivity : s ^ 2 * t ^ 1 ≠ 0) (by linear_combination (1/6) * E1 + (1/12) * E2)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (9/10) * E1 + (-1/2) * E2 + (-3/5) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-1/2) * E2 + (3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (9/10) * E1 + (-1/2) * E2 + (-3/5) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-1/2) * E2 + (3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (11/14) * E1 + (-1/2) * E2 + (-1/7) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (1) * E1 + (-1/2) * E2 + (-1) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (9/10) * E1 + (-1/2) * E2 + (-3/5) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (-1/2) * E2 + (3) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (11/14) * E1 + (-1/2) * E2 + (-1/7) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (1) * E1 + (-1/2) * E2 + (-1) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (11/14) * E1 + (-1/2) * E2 + (-1/7) * E3)
  · exact (by positivity : s ^ 1 * t ^ 2 ≠ 0) (by linear_combination (1) * E1 + (-1/2) * E2 + (-1) * E3)
  · exact (by positivity : s ^ 2 * t ^ 1 ≠ 0) (by linear_combination (5/18) * E1 + (-1/9) * E3)
  · exact (by positivity : s ^ 2 * t ^ 1 ≠ 0) (by linear_combination (1/3) * E1 + (-1/3) * E3)

lemma sd_sq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

lemma sd_or {x y : EuclideanSpace ℝ (Fin 2)} {c e : ℝ} (h : dist x y = c ∨ dist x y = e) :
    (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = c ^ 2 ∨ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = e ^ 2 := by
  rw [← sd_sq]; rcases h with h | h <;> simp [h]

/-- No equilateral triangle plus two more points in a planar two-distance set. -/
lemma sd_five (P0 P1 P2 Q R : EuclideanSpace ℝ (Fin 2)) (c e : ℝ) (hc : 0 < c) (he : 0 < e)
    (h01 : dist P0 P1 = c) (h02 : dist P0 P2 = c) (h12 : dist P1 P2 = c)
    (hQ0 : dist Q P0 = c ∨ dist Q P0 = e) (hQ1 : dist Q P1 = c ∨ dist Q P1 = e)
    (hQ2 : dist Q P2 = c ∨ dist Q P2 = e) (hR0 : dist R P0 = c ∨ dist R P0 = e)
    (hR1 : dist R P1 = c ∨ dist R P1 = e) (hR2 : dist R P2 = c ∨ dist R P2 = e)
    (hQR : dist Q R = c ∨ dist Q R = e) : False := by
  have s01 := sd_sq P0 P1
  have s02 := sd_sq P0 P2
  have s12 := sd_sq P1 P2
  rw [h01] at s01; rw [h02] at s02; rw [h12] at s12
  have E1 := sd_gram (P0 0) (P0 1) (P1 0) (P1 1) (P2 0) (P2 1) (Q 0) (Q 1) (Q 0) (Q 1)
  have E2 := sd_gram (P0 0) (P0 1) (P1 0) (P1 1) (P2 0) (P2 1) (R 0) (R 1) (R 0) (R 1)
  have E3 := sd_gram (P0 0) (P0 1) (P1 0) (P1 1) (P2 0) (P2 1) (Q 0) (Q 1) (R 0) (R 1)
  rw [← s01, ← s02, ← s12] at E1 E2 E3
  exact sd_alg (c ^ 2) (e ^ 2) _ _ _ _ _ _ _ (by positivity) (by positivity)
    (sd_or hQ0) (sd_or hQ1) (sd_or hQ2) (sd_or hR0) (sd_or hR1) (sd_or hR2) (sd_or hQR)
    _ _ (by ring) (by ring) E1 E2 E3

lemma sd_two_vals {D : Finset ℝ} (hD : D.card ≤ 2) {c c' v : ℝ} (hc : c ∈ D) (hc' : c' ∈ D)
    (hne : c ≠ c') (hv : v ∈ D) : v = c ∨ v = c' := by
  by_contra h
  push Not at h
  have hsub : ({c, c', v} : Finset ℝ) ⊆ D := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have h3 : ({c, c', v} : Finset ℝ).card = 3 :=
    Finset.card_eq_three.mpr ⟨c, c', v, hne, fun h' => h.1 h'.symm, fun h' => h.2 h'.symm, rfl⟩
  have := Finset.card_le_card hsub
  omega

lemma sd_triangle (S : Finset (EuclideanSpace ℝ (Fin 2))) (hcard : S.card = 6) {c e : ℝ}
    (hD : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → dist p q = c ∨ dist p q = e) (hc : 0 < c) (he : 0 < e)
    {x y z : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h1 : dist x y = c) (h2 : dist x z = c) (h3 : dist y z = c) : False := by
  have hcard' : 2 < (((S.erase x).erase y).erase z).card := by
    rw [Finset.card_erase_of_mem (by simp [hz, hyz.symm, hxz.symm]),
      Finset.card_erase_of_mem (by simp [hy, hxy.symm]), Finset.card_erase_of_mem hx, hcard]
    omega
  obtain ⟨u, hu, v, hv, _, -, huv, -, -⟩ := Finset.two_lt_card.mp hcard'
  simp only [Finset.mem_erase] at hu hv
  exact sd_five x y z u v c e hc he h1 h2 h3 (hD u hu.2.2.2 x hx hu.2.2.1) (hD u hu.2.2.2 y hy hu.2.1)
    (hD u hu.2.2.2 z hz hu.1) (hD v hv.2.2.2 x hx hv.2.2.1) (hD v hv.2.2.2 y hy hv.2.1)
    (hD v hv.2.2.2 z hz hv.1) (hD u hu.2.2.2 v hv.2.2.2 huv)

theorem solution (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hcard : S.card = 6) :
    3 ≤ (S.offDiag.image (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      dist p.1 p.2)).card := by
  by_contra hlt
  push Not at hlt
  set D := S.offDiag.image (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
    dist p.1 p.2) with hDdef
  have hD2 : D.card ≤ 2 := by omega
  have mem : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → dist p q ∈ D := fun p hp q hq hpq =>
    Finset.mem_image.mpr ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, rfl⟩
  have pos : ∀ p q : EuclideanSpace ℝ (Fin 2), p ≠ q → 0 < dist p q := fun p q hpq =>
    dist_pos.mpr hpq
  have tri : ∀ c ∈ D, ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z →
      dist x y = c → dist x z = c → dist y z = c → False := by
    intro c hcD x hx y hy z hz hxy hxz hyz h1 h2 h3
    have hc : 0 < c := h1 ▸ pos x y hxy
    by_cases hex : ∃ v ∈ D, v ≠ c
    · obtain ⟨v, hvD, hvc⟩ := hex
      obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hvD
      rw [Finset.mem_offDiag] at hpq
      exact sd_triangle S hcard
        (fun a ha b hb hab => sd_two_vals hD2 hcD hvD (Ne.symm hvc) (mem a ha b hb hab))
        hc (pos p q hpq.2.2) hx hy hz hxy hxz hyz h1 h2 h3
    · push Not at hex
      exact sd_triangle S hcard (e := c) (fun a ha b hb hab => Or.inl (hex _ (mem a ha b hb hab)))
        hc hc hx hy hz hxy hxz hyz h1 h2 h3
  obtain ⟨x0, hx0⟩ : S.Nonempty := by rw [← Finset.card_pos]; omega
  have hT : (S.erase x0).card = 5 := by rw [Finset.card_erase_of_mem hx0, hcard]
  obtain ⟨c, hcD, hF⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := S.erase x0) (t := D) (f := fun y => dist x0 y) (n := 2)
    (fun y hy => mem x0 hx0 y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm)
    (by omega)
  obtain ⟨y1, h1, y2, h2, y3, h3, h12, h13, h23⟩ := Finset.two_lt_card.mp hF
  simp only [Finset.mem_filter, Finset.mem_erase] at h1 h2 h3
  by_cases e12 : dist y1 y2 = c
  · exact tri c hcD x0 hx0 y1 h1.1.2 y2 h2.1.2 (Ne.symm h1.1.1) (Ne.symm h2.1.1) h12
      h1.2 h2.2 e12
  by_cases e13 : dist y1 y3 = c
  · exact tri c hcD x0 hx0 y1 h1.1.2 y3 h3.1.2 (Ne.symm h1.1.1) (Ne.symm h3.1.1) h13
      h1.2 h3.2 e13
  by_cases e23 : dist y2 y3 = c
  · exact tri c hcD x0 hx0 y2 h2.1.2 y3 h3.1.2 (Ne.symm h2.1.1) (Ne.symm h3.1.1) h23
      h2.2 h3.2 e23
  have d12 := mem y1 h1.1.2 y2 h2.1.2 h12
  have r13 := sd_two_vals hD2 hcD d12 (Ne.symm e12) (mem y1 h1.1.2 y3 h3.1.2 h13)
  have r23 := sd_two_vals hD2 hcD d12 (Ne.symm e12) (mem y2 h2.1.2 y3 h3.1.2 h23)
  exact tri (dist y1 y2) d12 y1 h1.1.2 y2 h2.1.2 y3 h3.1.2 h12 h13 h23 rfl
    (r13.resolve_left e13) (r23.resolve_left e23)
