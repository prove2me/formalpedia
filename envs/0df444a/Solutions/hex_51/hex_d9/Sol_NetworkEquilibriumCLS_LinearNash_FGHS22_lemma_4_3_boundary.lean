-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS22.lemma_4_3_boundary
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:57:12.157523+00:00
-- url     : https://prove2.me/submissions/fcaa8143-0a04-44f6-9a04-849be0a0ea5d

import Mathlib
import Definitions.hex_d9.hex_2e.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Bicubic

open NetworkEquilibriumCLS.LinearNash.FGHS22

theorem FGAux.reflY_fx (s : Sq) (x y : ℝ) : s.reflY.fx x y = s.fx x (1 - y) := by
  simp only [Sq.fx, Sq.reflY, hv0, hv1, hs0, hs1, dhv0, dhv1, dhs0, dhs1]; ring
theorem FGAux.reflY_fy (s : Sq) (x y : ℝ) : s.reflY.fy x y = -s.fy x (1 - y) := by
  simp only [Sq.fy, Sq.reflY, hv0, hv1, hs0, hs1, dhv0, dhv1, dhs0, dhs1]; ring
theorem FGAux.swap_fx (s : Sq) (x y : ℝ) : s.swap.fx x y = s.fy y x := by
  simp only [Sq.fx, Sq.fy, Sq.swap, hv0, hv1, hs0, hs1, dhv0, dhv1, dhs0, dhs1]; ring
theorem FGAux.swap_fy (s : Sq) (x y : ℝ) : s.swap.fy x y = s.fx y x := by
  simp only [Sq.fx, Sq.fy, Sq.swap, hv0, hv1, hs0, hs1, dhv0, dhv1, dhs0, dhs1]; ring
theorem FGAux.neg_fx (s : Sq) (x y : ℝ) : s.neg.fx x y = -s.fx x y := by
  simp only [Sq.fx, Sq.neg, hv0, hv1, hs0, hs1, dhv0, dhv1, dhs0, dhs1]; ring
theorem FGAux.neg_fy (s : Sq) (x y : ℝ) : s.neg.fy x y = -s.fy x y := by
  simp only [Sq.fy, Sq.neg, hv0, hv1, hs0, hs1, dhv0, dhv1, dhs0, dhs1]; ring

theorem solution (c a : ℝ) (r0 r1 : Corner) :
    (∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      (Sq.mk (mkCorner c .right) (mkCorner a .right) r0 r1).fx 0 y < -(1/100)) ∧
    (a + 1 ≤ c → ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      (Sq.mk (mkCorner c .up) (mkCorner a .up) r0 r1).fy 0 y < -(1/100)) ∧
    (a + 1 ≤ c → ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      (Sq.mk (mkCorner c .up) (mkCorner a .right) r0 r1).fx 0 y < -(1/100) ∨
      (Sq.mk (mkCorner c .up) (mkCorner a .right) r0 r1).fy 0 y < -(1/100)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y _ _
    have : (Sq.mk (mkCorner c .right) (mkCorner a .right) r0 r1).fx 0 y = -1/2 := by
      simp only [Sq.fx, mkCorner, Arrow.gx, Arrow.gy, hv0, hv1, hs0, hs1, dhv0, dhv1, dhs0, dhs1]; ring
    rw [this]; norm_num
  · intro hca y hy0 hy1
    have : (Sq.mk (mkCorner c .up) (mkCorner a .up) r0 r1).fy 0 y =
        -1/2 - 3 * (2 * c - 2 * a - 1) * ((1 - y) * y) := by
      simp only [Sq.fy, mkCorner, Arrow.gx, Arrow.gy, hv0, hv1, hs0, hs1, dhv0, dhv1, dhs0, dhs1]; ring
    rw [this]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 2 * c - 2 * a - 1)
      (mul_nonneg (by linarith : (0:ℝ) ≤ 1 - y) hy0)]
  · intro hca y hy0 hy1
    rcases le_or_gt (1/2) y with hy | hy
    · left
      have : (Sq.mk (mkCorner c .up) (mkCorner a .right) r0 r1).fx 0 y =
          -1/2 * (y ^ 2 * (3 - 2 * y)) := by
        simp only [Sq.fx, mkCorner, Arrow.gx, Arrow.gy, hv0, hv1, hs0, hs1, dhv0, dhv1, dhs0, dhs1]; ring
      rw [this]
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ y - 1/2) (by linarith : (0:ℝ) ≤ 1 - y),
        mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ y - 1/2) (by linarith : (0:ℝ) ≤ 1 - y)) hy0]
    · right
      have : (Sq.mk (mkCorner c .up) (mkCorner a .right) r0 r1).fy 0 y =
          -1/2 * (1 - y) * (1 + 3 * (4 * c - 4 * a - 1) * y) := by
        simp only [Sq.fy, mkCorner, Arrow.gx, Arrow.gy, hv0, hv1, hs0, hs1, dhv0, dhv1, dhs0, dhs1]; ring
      rw [this]
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 4 * c - 4 * a - 1) hy0)
        (by linarith : (0:ℝ) ≤ 1 - y)]
