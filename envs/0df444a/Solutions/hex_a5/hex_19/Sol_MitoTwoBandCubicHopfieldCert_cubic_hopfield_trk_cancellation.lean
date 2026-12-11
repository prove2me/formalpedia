-- Prove2me | solution 1 for MitoTwoBandCubicHopfieldCert.cubic_hopfield_trk_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:23:13.940409+00:00
-- url     : https://prove2.me/submissions/5aafb786-47d6-42d7-954e-e29fba85450b

import Definitions.hex_ce.hex_95.Def_MitoTwoBandCubicHopfieldCert_90TT9X

open MitoTwoBandCubicHopfieldCert

theorem solution (X wc w1 w2 g1 g2 : Int) :
    Q3_expanded X wc w1 w2 g1 g2 = Q3_factored X wc w1 w2 g1 g2 := by
  unfold Q3_expanded Q3_factored
  have h1 :
      (w1 * w2 * (X - wc * wc) - 4 * wc * (g1 * g1 * w2 + g2 * g2 * w1)) *
        (X - w1 * w1) * (X - w2 * w2) =
      w1 * w2 * (X - wc * wc) * (X - w1 * w1) * (X - w2 * w2) -
        4 * wc * (g1 * g1 * w2 + g2 * g2 * w1) * (X - w1 * w1) * (X - w2 * w2) := by
    rw [Int.sub_mul, Int.sub_mul]
  rw [h1]
  have h2 :
      4 * wc * (g1 * g1 * w2 + g2 * g2 * w1) * (X - w1 * w1) * (X - w2 * w2) +
        4 * wc * w1 * w2 * (g1 * g1 * w1 * (X - w2 * w2) + g2 * g2 * w2 * (X - w1 * w1)) =
      4 * wc * X * (g1 * g1 * w2 * (X - w2 * w2) + g2 * g2 * w1 * (X - w1 * w1)) := by
    have ha :
        4 * wc * (g1 * g1 * w2 + g2 * g2 * w1) * (X - w1 * w1) * (X - w2 * w2) =
        4 * wc * (g1 * g1 * w2 * (X - w1 * w1) * (X - w2 * w2) +
                  g2 * g2 * w1 * (X - w1 * w1) * (X - w2 * w2)) := by
      rw [Int.mul_add (4 * wc), Int.add_mul, Int.add_mul]
      simp only [Int.mul_assoc]
      rw [← Int.mul_add, ← Int.mul_add]
    have hb :
        4 * wc * w1 * w2 * (g1 * g1 * w1 * (X - w2 * w2) + g2 * g2 * w2 * (X - w1 * w1)) =
        4 * wc * (g1 * g1 * w2 * (w1 * w1) * (X - w2 * w2) +
                  g2 * g2 * w1 * (w2 * w2) * (X - w1 * w1)) := by
      rw [Int.mul_add]
      have hL :
          4 * wc * w1 * w2 * (g1 * g1 * w1 * (X - w2 * w2)) =
          4 * wc * (g1 * g1 * w2 * (w1 * w1) * (X - w2 * w2)) := by
        simp only [Int.mul_assoc]
        ac_rfl
      have hR :
          4 * wc * w1 * w2 * (g2 * g2 * w2 * (X - w1 * w1)) =
          4 * wc * (g2 * g2 * w1 * (w2 * w2) * (X - w1 * w1)) := by
        simp only [Int.mul_assoc]
        ac_rfl
      rw [hL, hR, ← Int.mul_add]
    have hc1 :
        g1 * g1 * w2 * (X - w1 * w1) * (X - w2 * w2) +
          g1 * g1 * w2 * (w1 * w1) * (X - w2 * w2) =
        X * (g1 * g1 * w2 * (X - w2 * w2)) := by
      have hm :
          g1 * g1 * w2 * (X - w1 * w1) * (X - w2 * w2) +
            g1 * g1 * w2 * (w1 * w1) * (X - w2 * w2) =
          g1 * g1 * w2 * ((X - w1 * w1) + w1 * w1) * (X - w2 * w2) := by
        rw [← Int.add_mul, ← Int.mul_add]
      rw [hm]
      have hs : (X - w1 * w1) + w1 * w1 = X := by omega
      rw [hs]
      ac_rfl
    have hc2 :
        g2 * g2 * w1 * (X - w1 * w1) * (X - w2 * w2) +
          g2 * g2 * w1 * (w2 * w2) * (X - w1 * w1) =
        X * (g2 * g2 * w1 * (X - w1 * w1)) := by
      have hm1 :
          g2 * g2 * w1 * (X - w1 * w1) * (X - w2 * w2) =
          g2 * g2 * w1 * (X - w1 * w1) * (X - w2 * w2) := rfl
      have hm2 :
          g2 * g2 * w1 * (w2 * w2) * (X - w1 * w1) =
          g2 * g2 * w1 * (X - w1 * w1) * (w2 * w2) := by ac_rfl
      rw [hm2, ← Int.mul_add]
      have hs : (X - w2 * w2) + w2 * w2 = X := by omega
      rw [hs]
      ac_rfl
    rw [ha, hb, ← Int.mul_add]
    have hsum :
        (g1 * g1 * w2 * (X - w1 * w1) * (X - w2 * w2) +
          g2 * g2 * w1 * (X - w1 * w1) * (X - w2 * w2)) +
        (g1 * g1 * w2 * (w1 * w1) * (X - w2 * w2) +
          g2 * g2 * w1 * (w2 * w2) * (X - w1 * w1)) =
        X * (g1 * g1 * w2 * (X - w2 * w2) + g2 * g2 * w1 * (X - w1 * w1)) := by
      have hre :
          (g1 * g1 * w2 * (X - w1 * w1) * (X - w2 * w2) +
            g2 * g2 * w1 * (X - w1 * w1) * (X - w2 * w2)) +
          (g1 * g1 * w2 * (w1 * w1) * (X - w2 * w2) +
            g2 * g2 * w1 * (w2 * w2) * (X - w1 * w1)) =
          (g1 * g1 * w2 * (X - w1 * w1) * (X - w2 * w2) +
            g1 * g1 * w2 * (w1 * w1) * (X - w2 * w2)) +
          (g2 * g2 * w1 * (X - w1 * w1) * (X - w2 * w2) +
            g2 * g2 * w1 * (w2 * w2) * (X - w1 * w1)) := by omega
      rw [hre, hc1, hc2, ← Int.mul_add]
    rw [hsum]
    ac_rfl
  omega
