-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS22.lemma_4_3_group3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:57:12.182047+00:00
-- url     : https://prove2.me/submissions/89c96a5b-187c-4030-9092-7010baee0cb2

import Mathlib
import Definitions.hex_d9.hex_2e.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Bicubic

open NetworkEquilibriumCLS.LinearNash.FGHS22

theorem FGAux.sbound (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    0 ≤ y ^ 2 * (3 - 2 * y) ∧ y ^ 2 * (3 - 2 * y) ≤ 1 := by
  constructor
  · have : 0 ≤ 3 - 2 * y := by linarith
    positivity
  · nlinarith [mul_nonneg (sq_nonneg (1 - y)) (by linarith : (0:ℝ) ≤ 1 + 2 * y)]

theorem FGAux.lt_abs_of_le_neg {t : ℝ} {e : ℝ} (h : t ≤ e) (he : e < -(1/100)) : 1 / 100 < |t| := by
  rw [abs_of_neg (by linarith)]; linarith

theorem solution (a b c d : ℝ) (h1 : b + 1 ≤ a) (h2 : a + 1 ≤ c) (h3 : b + 1 ≤ d)
    (h4 : d - 1 ≤ c) :
    (Sq.mk (mkCorner c .up) (mkCorner a .right) (mkCorner d .up) (mkCorner b .up)).Good := by
  intro x y hx0 hx1 hy0 hy1
  obtain ⟨sy0, sy1⟩ := FGAux.sbound y hy0 hy1
  obtain ⟨sx0, sx1⟩ := FGAux.sbound x hx0 hx1
  by_cases hreg : x ≤ 1/2 ∧ 2/3 ≤ y
  · left
    obtain ⟨hxl, hyl⟩ := hreg
    have key : (Sq.mk (mkCorner c .up) (mkCorner a .right) (mkCorner d .up)
        (mkCorner b .up)).fx x y = -1/2 * (1 - x) * (y ^ 2 * (3 - 2 * y) + 3 * x * (y ^ 2 -
          2 * (y ^ 2 * (3 - 2 * y)) + 4 * (a - b) * (y ^ 2 * (3 - 2 * y)) +
          4 * (c - d) * (1 - y ^ 2 * (3 - 2 * y)))) := by
      simp only [Sq.fx, mkCorner, Arrow.gx, Arrow.gy, hv0, hv1, hs0, hs1, dhv0, dhv1, dhs0, dhs1]; ring
    have hs23 : 2 / 3 ≤ y ^ 2 * (3 - 2 * y) := by
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ y - 2/3) (by linarith : (0:ℝ) ≤ 1 - y),
        mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ y - 2/3) (by linarith : (0:ℝ) ≤ 1 - y)) hy0]
    have hbr : 0 ≤ y ^ 2 - 2 * (y ^ 2 * (3 - 2 * y)) + 4 * (a - b) * (y ^ 2 * (3 - 2 * y)) +
          4 * (c - d) * (1 - y ^ 2 * (3 - 2 * y)) := by
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ a - b - 1) sy0,
        mul_nonneg (by linarith : (0:ℝ) ≤ c - d + 1) (by linarith : (0:ℝ) ≤ 1 - y ^ 2 * (3 - 2 * y))]
    rw [key]
    exact FGAux.lt_abs_of_le_neg (e := -1/6)
      (by nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 1 - x) hx0) hbr]) (by norm_num)
  · right
    have key : (Sq.mk (mkCorner c .up) (mkCorner a .right) (mkCorner d .up)
        (mkCorner b .up)).fy x y = -1/2 + y / 2 * (y * (1 - x ^ 2 * (3 - 2 * x)) - (1 - y) *
          (8 + 3 * x * (2 - x) - 5 * (x ^ 2 * (3 - 2 * x)) + 12 * (d - b - 1) * (x ^ 2 * (3 - 2 * x)) +
            12 * (c - a - 1) * (1 - x ^ 2 * (3 - 2 * x)))) := by
      simp only [Sq.fy, mkCorner, Arrow.gx, Arrow.gy, hv0, hv1, hs0, hs1, dhv0, dhv1, dhs0, dhs1]; ring
    have hbr : 0 ≤ 8 + 3 * x * (2 - x) - 5 * (x ^ 2 * (3 - 2 * x)) + 12 * (d - b - 1) * (x ^ 2 * (3 - 2 * x)) +
            12 * (c - a - 1) * (1 - x ^ 2 * (3 - 2 * x)) := by
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ d - b - 1) sx0,
        mul_nonneg (by linarith : (0:ℝ) ≤ c - a - 1) (by linarith : (0:ℝ) ≤ 1 - x ^ 2 * (3 - 2 * x)),
        mul_nonneg hx0 (by linarith : (0:ℝ) ≤ 2 - x)]
    have hm : y * (y * (1 - x ^ 2 * (3 - 2 * x))) ≤ 1 / 2 := by
      rcases not_and_or.mp hreg with hx | hy
      · push Not at hx
        have : 1 - x ^ 2 * (3 - 2 * x) ≤ 1 / 2 := by
          nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ x - 1/2) (by linarith : (0:ℝ) ≤ x - 1/2))
            (by linarith : (0:ℝ) ≤ 1 + 2 * (x - 1/2) * 0 + 2 * x), mul_nonneg (by linarith : (0:ℝ) ≤ x - 1/2) (by linarith : (0:ℝ) ≤ 1 - x)]
        nlinarith [mul_nonneg hy0 hy0, mul_le_mul_of_nonneg_left hy1 hy0]
      · push Not at hy
        have : y * y ≤ 4 / 9 := by nlinarith
        nlinarith [mul_nonneg (mul_nonneg hy0 hy0) (by linarith : (0:ℝ) ≤ 1 - x ^ 2 * (3 - 2 * x))]
    rw [key]
    exact FGAux.lt_abs_of_le_neg (e := -1/4)
      (by nlinarith [mul_nonneg (mul_nonneg hy0 (by linarith : (0:ℝ) ≤ 1 - y)) hbr]) (by norm_num)
