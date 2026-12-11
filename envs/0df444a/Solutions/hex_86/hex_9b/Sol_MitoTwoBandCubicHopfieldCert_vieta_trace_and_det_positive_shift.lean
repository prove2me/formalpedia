-- Prove2me | solution 1 for MitoTwoBandCubicHopfieldCert.vieta_trace_and_det_positive_shift
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:25:12.947942+00:00
-- url     : https://prove2.me/submissions/aea0e4f2-7b49-4724-bc9e-ed75880dd6a5

import Definitions.hex_ce.hex_95.Def_MitoTwoBandCubicHopfieldCert_90TT9X

open MitoTwoBandCubicHopfieldCert

theorem solution (wc w1 w2 g1 g2 : Int)
    (hwc : 0 < wc) (hw1 : 0 < w1) (hw2 : 0 < w2) (hg1 : 0 < g1) (hg2 : 0 < g2) :
    0 < 4 * wc * (g1 * g1 * w2 + g2 * g2 * w1) /\
    0 < 4 * wc * (g1 * g1 * w2 * w2 * w2 + g2 * g2 * w1 * w1 * w1) /\
    0 < (wc * wc) * (w1 * w1) * (w2 * w2) := by
  have p1 : 0 < g1 * g1 * w2 := Int.mul_pos (Int.mul_pos hg1 hg1) hw2
  have p2 : 0 < g2 * g2 * w1 := Int.mul_pos (Int.mul_pos hg2 hg2) hw1
  have p3 : 0 < g1 * g1 * w2 * w2 * w2 :=
    Int.mul_pos (Int.mul_pos p1 hw2) hw2
  have p4 : 0 < g2 * g2 * w1 * w1 * w1 :=
    Int.mul_pos (Int.mul_pos p2 hw1) hw1
  have hwc4 : 0 < 4 * wc := by omega
  have hdet : 0 < (wc * wc) * (w1 * w1) * (w2 * w2) :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos hwc hwc) (Int.mul_pos hw1 hw1)) (Int.mul_pos hw2 hw2)
  exact ⟨Int.mul_pos hwc4 (by omega), Int.mul_pos hwc4 (by omega), hdet⟩
