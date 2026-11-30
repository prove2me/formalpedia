-- Prove2me | solution 1 for SoberonConvexBody.wulff_scalar_gap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:08:57.326221+00:00
-- url     : https://prove2.me/submissions/c87033b1-9126-4630-ac69-0c3c1f1fbad0

import Mathlib
import Definitions.hex_88.hex_ba.Def_SoberonConvexBody_Geometry
import Definitions.hex_4b.hex_eb.Def_SoberonConvexBody_WulffComparison

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
namespace SoberonConvexBody
theorem _root_.solution
    {eps L M D t d a : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hD : L^2 / 8 ≤ D)
    (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hd0 : 0 ≤ d) (hd2 : d^2 = 2 * (1 - t))
    (ha : |a| ≤ L * d + M * (1 - t))
    (heM : |eps| * M ≤ 1)
    (heL : |eps| * L ≤ 1 / 8) :
    0 ≤ (1 - t) + (eps / 4) * a + D * eps^2 * t := by
  have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hD0 : 0 ≤ D := by
    have hsq : 0 ≤ L^2 := sq_nonneg L
    nlinarith
  have ha' : -(L * d + M * (1 - t)) ≤ a := (neg_le_of_abs_le ha)
  have habse : 0 ≤ |eps| := abs_nonneg eps
  have hLd0 : 0 ≤ L * d := mul_nonneg hL hd0
  have hMa0 : 0 ≤ M * (1 - t) := mul_nonneg hM h1mt
  have heterm :
      (eps / 4) * a ≥ -(|eps| / 4) * (L * d + M * (1 - t)) := by
    by_cases he : 0 ≤ eps
    · rw [abs_of_nonneg he]
      have hscale : 0 ≤ eps / 4 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left ha' hscale]
    · have he' : eps < 0 := lt_of_not_ge he
      rw [abs_of_neg he']
      have haupper : a ≤ L * d + M * (1 - t) := le_of_abs_le ha
      have hscale : eps / 4 ≤ 0 := by linarith
      have := mul_le_mul_of_nonpos_left haupper hscale
      nlinarith
  have hMpart : (|eps| / 4) * (M * (1 - t)) ≤ (1 - t) / 4 := by
    have := mul_le_mul_of_nonneg_right heM h1mt
    nlinarith
  have hYoung :
      (|eps| / 4) * (L * d) ≤ (1 - t) / 2 + eps^2 * L^2 / 16 := by
    have hs : 0 ≤ (d / 2 - |eps| * L / 4)^2 := sq_nonneg _
    have hepssq : (|eps| * L / 4)^2 = eps^2 * L^2 / 16 := by
      calc
        (|eps| * L / 4)^2 = |eps|^2 * L^2 / 16 := by ring
        _ = eps^2 * L^2 / 16 := by rw [sq_abs]
    nlinarith
  by_cases ht : (1 / 2 : ℝ) ≤ t
  · have hDt : L^2 / 16 ≤ D * t := by
      have hleft : L^2 / 16 ≤ (L^2 / 8) * t := by
        have := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ L^2 / 8)
        nlinarith
      have hright : (L^2 / 8) * t ≤ D * t :=
        mul_le_mul_of_nonneg_right hD (le_of_lt ht0)
      exact hleft.trans hright
    have hDt' : eps^2 * L^2 / 16 ≤ D * eps^2 * t := by
      have he2 : 0 ≤ eps^2 := sq_nonneg eps
      nlinarith [mul_le_mul_of_nonneg_left hDt he2]
    nlinarith
  · have htlt : t < 1 / 2 := lt_of_not_ge ht
    have h1mt2 : 1 / 2 < 1 - t := by linarith
    have hd2lt : d^2 < 2 := by nlinarith
    have hdlt2 : d < 2 := by nlinarith [sq_nonneg (d - 2), sq_nonneg d]
    have hLpart : (|eps| / 4) * (L * d) ≤ 1 / 16 := by
      have hprod1 : |eps| * L * d ≤ (1 / 8 : ℝ) * d :=
        mul_le_mul_of_nonneg_right heL hd0
      have hprod2 : (1 / 8 : ℝ) * d < 1 / 4 := by
        have := mul_lt_mul_of_pos_left hdlt2 (by norm_num : (0 : ℝ) < 1 / 8)
        nlinarith
      nlinarith
    have hDterm : 0 ≤ D * eps^2 * t := by positivity
    nlinarith
end SoberonConvexBody
