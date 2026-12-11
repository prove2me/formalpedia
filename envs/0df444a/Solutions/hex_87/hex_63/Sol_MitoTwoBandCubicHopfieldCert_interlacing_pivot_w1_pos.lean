-- Prove2me | solution 1 for MitoTwoBandCubicHopfieldCert.interlacing_pivot_w1_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:23:59.502562+00:00
-- url     : https://prove2.me/submissions/2265f0b5-bde7-4985-b416-cc42e313d533

import Definitions.hex_ce.hex_95.Def_MitoTwoBandCubicHopfieldCert_90TT9X
import Theorems.hex_a5.hex_19.Thm_MitoTwoBandCubicHopfieldCert_cubic_hopfield_trk_cancellation

open MitoTwoBandCubicHopfieldCert

theorem solution (wc w1 w2 g1 g2 : Int)
    (hwc : 0 < wc) (hw1 : 0 < w1) (hw12 : w1 < w2) (hg1 : 0 < g1) :
    Q3_expanded (w1 * w1) wc w1 w2 g1 g2 =
      4 * wc * (w1 * w1) * (g1 * g1) * w2 * (w2 * w2 - w1 * w1) /\
    0 < Q3_expanded (w1 * w1) wc w1 w2 g1 g2 := by
  rw [cubic_hopfield_trk_cancellation]
  unfold Q3_factored
  have hzero : w1 * w1 - w1 * w1 = 0 := by omega
  rw [hzero]
  simp only [Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_sub]
  have hneg : -(4 * wc * (w1 * w1) * (g1 * g1 * w2 * (w1 * w1 - w2 * w2))) =
      4 * wc * (w1 * w1) * (g1 * g1) * w2 * (w2 * w2 - w1 * w1) := by
    have hs : w1 * w1 - w2 * w2 = -(w2 * w2 - w1 * w1) := by omega
    rw [hs]
    simp only [Int.mul_neg, Int.neg_neg, Int.mul_assoc]
  rw [hneg]
  have hw2 : 0 < w2 := by omega
  have hdiff : 0 < w2 * w2 - w1 * w1 := by
    have hlt1 : w1 * w1 < w1 * w2 := Int.mul_lt_mul_of_pos_left hw12 hw1
    have hlt2 : w1 * w2 < w2 * w2 := Int.mul_lt_mul_of_pos_right hw12 hw2
    omega
  have hpos : 0 < 4 * wc * (w1 * w1) * (g1 * g1) * w2 * (w2 * w2 - w1 * w1) := by
    have p1 : 0 < 4 * wc := by omega
    have p2 : 0 < w1 * w1 := Int.mul_pos hw1 hw1
    have p3 : 0 < g1 * g1 := Int.mul_pos hg1 hg1
    exact Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos p1 p2) p3) hw2) hdiff
  exact ⟨rfl, hpos⟩
