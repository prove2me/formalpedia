-- Prove2me | solution 1 for MitoTwoBandCubicHopfieldCert.no_superradiant_instability_all_u
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:23:42.491523+00:00
-- url     : https://prove2.me/submissions/a7b22f5a-d16b-4e49-8625-5f1a72733469

import Definitions.hex_ce.hex_95.Def_MitoTwoBandCubicHopfieldCert_90TT9X
import Theorems.hex_a5.hex_19.Thm_MitoTwoBandCubicHopfieldCert_cubic_hopfield_trk_cancellation
import Theorems.hex_7e.hex_bb.Thm_MitoTwoBandCubicHopfieldCert_int_sq_nonneg

open MitoTwoBandCubicHopfieldCert

theorem solution (u wc w1 w2 g1 g2 : Int)
    (hu : 0 <= u) (hwc : 0 < wc) (hw1 : 0 < w1) (hw2 : 0 < w2) :
    Q3_expanded (-u) wc w1 w2 g1 g2 < 0 := by
  rw [cubic_hopfield_trk_cancellation]
  unfold Q3_factored
  have ha : 0 < u + wc * wc := by
    have := Int.mul_pos hwc hwc
    omega
  have hb : 0 < u + w1 * w1 := by
    have := Int.mul_pos hw1 hw1
    omega
  have hc : 0 < u + w2 * w2 := by
    have := Int.mul_pos hw2 hw2
    omega
  have h12 : 0 < w1 * w2 := Int.mul_pos hw1 hw2
  have hprod : 0 < w1 * w2 * (u + wc * wc) * (u + w1 * w1) * (u + w2 * w2) :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos h12 ha) hb) hc
  have ht1 :
      w1 * w2 * (-u - wc * wc) * (-u - w1 * w1) * (-u - w2 * w2) =
      -(w1 * w2 * (u + wc * wc) * (u + w1 * w1) * (u + w2 * w2)) := by
    have s1 : -u - wc * wc = -(u + wc * wc) := by omega
    have s2 : -u - w1 * w1 = -(u + w1 * w1) := by omega
    have s3 : -u - w2 * w2 = -(u + w2 * w2) := by omega
    rw [s1, s2, s3]
    simp [Int.mul_neg, Int.neg_mul, Int.neg_neg]
  have hg1 : 0 <= g1 * g1 * w2 * (u + w2 * w2) :=
    Int.mul_nonneg (Int.mul_nonneg (int_sq_nonneg g1) (by omega)) (by omega)
  have hg2 : 0 <= g2 * g2 * w1 * (u + w1 * w1) :=
    Int.mul_nonneg (Int.mul_nonneg (int_sq_nonneg g2) (by omega)) (by omega)
  have h4u : 0 <= 4 * wc * u := Int.mul_nonneg (by omega) hu
  have ht2 :
      -(4 * wc * (-u) * (g1 * g1 * w2 * (-u - w2 * w2) + g2 * g2 * w1 * (-u - w1 * w1))) =
      -(4 * wc * u * (g1 * g1 * w2 * (u + w2 * w2) + g2 * g2 * w1 * (u + w1 * w1))) := by
    have s2 : -u - w2 * w2 = -(u + w2 * w2) := by omega
    have s1 : -u - w1 * w1 = -(u + w1 * w1) := by omega
    rw [s2, s1]
    simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg, ← Int.neg_add]
  have ht2_nonneg : 0 <= 4 * wc * u * (g1 * g1 * w2 * (u + w2 * w2) + g2 * g2 * w1 * (u + w1 * w1)) :=
    Int.mul_nonneg h4u (by omega)
  rw [ht1]
  have hsub :
      -(w1 * w2 * (u + wc * wc) * (u + w1 * w1) * (u + w2 * w2)) -
        4 * wc * (-u) * (g1 * g1 * w2 * (-u - w2 * w2) + g2 * g2 * w1 * (-u - w1 * w1)) =
      -(w1 * w2 * (u + wc * wc) * (u + w1 * w1) * (u + w2 * w2)) -
        4 * wc * u * (g1 * g1 * w2 * (u + w2 * w2) + g2 * g2 * w1 * (u + w1 * w1)) := by
    omega
  rw [hsub]
  omega
