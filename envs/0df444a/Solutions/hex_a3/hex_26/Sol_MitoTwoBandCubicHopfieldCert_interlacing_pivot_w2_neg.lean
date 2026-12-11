-- Prove2me | solution 1 for MitoTwoBandCubicHopfieldCert.interlacing_pivot_w2_neg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:24:16.403784+00:00
-- url     : https://prove2.me/submissions/2812dea8-1ae8-4fa6-aa1c-eb6f31492298

import Definitions.hex_ce.hex_95.Def_MitoTwoBandCubicHopfieldCert_90TT9X
import Theorems.hex_a5.hex_19.Thm_MitoTwoBandCubicHopfieldCert_cubic_hopfield_trk_cancellation

open MitoTwoBandCubicHopfieldCert

theorem solution (wc w1 w2 g1 g2 : Int)
    (hwc : 0 < wc) (hw1 : 0 < w1) (hw12 : w1 < w2) (hg2 : 0 < g2) :
    Q3_expanded (w2 * w2) wc w1 w2 g1 g2 =
      -(4 * wc * (w2 * w2) * (g2 * g2) * w1 * (w2 * w2 - w1 * w1)) /\
    Q3_expanded (w2 * w2) wc w1 w2 g1 g2 < 0 := by
  rw [cubic_hopfield_trk_cancellation]
  unfold Q3_factored
  have hzero : w2 * w2 - w2 * w2 = 0 := by omega
  rw [hzero]
  simp only [Int.mul_zero, Int.zero_add, Int.zero_sub]
  have heq : -(4 * wc * (w2 * w2) * (g2 * g2 * w1 * (w2 * w2 - w1 * w1))) =
      -(4 * wc * (w2 * w2) * (g2 * g2) * w1 * (w2 * w2 - w1 * w1)) := by
    simp only [Int.mul_assoc]
  rw [heq]
  have hw2 : 0 < w2 := by omega
  have hdiff : 0 < w2 * w2 - w1 * w1 := by
    have hlt1 : w1 * w1 < w1 * w2 := Int.mul_lt_mul_of_pos_left hw12 hw1
    have hlt2 : w1 * w2 < w2 * w2 := Int.mul_lt_mul_of_pos_right hw12 hw2
    omega
  have hpos : 0 < 4 * wc * (w2 * w2) * (g2 * g2) * w1 * (w2 * w2 - w1 * w1) := by
    have p1 : 0 < 4 * wc := by omega
    have p2 : 0 < w2 * w2 := Int.mul_pos hw2 hw2
    have p3 : 0 < g2 * g2 := Int.mul_pos hg2 hg2
    exact Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos p1 p2) p3) hw1) hdiff
  exact ⟨rfl, by omega⟩
