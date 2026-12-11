-- Prove2me | solution 1 for MitoTwoBandCubicHopfieldCert.upper_polariton_trace_ceiling_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:24:27.722296+00:00
-- url     : https://prove2.me/submissions/2c786d7d-aaba-43ed-ac60-068b9244c9d2

import Definitions.hex_ce.hex_95.Def_MitoTwoBandCubicHopfieldCert_90TT9X

open MitoTwoBandCubicHopfieldCert

theorem solution (A w1sq w2sq c1 c2 : Int)
    (hA : 0 < A) (hw1 : 0 < w1sq) (hw2 : 0 < w2sq)
    (hc1 : 0 <= c1) (hc2 : 0 <= c2) (hsum : c1 + c2 < A) :
    c1 * w1sq * (A + w1sq) + c2 * w2sq * (A + w2sq) <
      (w1sq + w2sq) * (A + w1sq) * (A + w2sq) := by
  have h1 : c1 * w1sq * (A + w1sq) < A * w1sq * (A + w1sq) := by
    have hca : c1 < A := by omega
    have hp : 0 < w1sq * (A + w1sq) := Int.mul_pos hw1 (by omega)
    have hlt := Int.mul_lt_mul_of_pos_right hca hp
    simpa [Int.mul_assoc] using hlt
  have h2 : c2 * w2sq * (A + w2sq) < A * w2sq * (A + w2sq) := by
    have hca : c2 < A := by omega
    have hp : 0 < w2sq * (A + w2sq) := Int.mul_pos hw2 (by omega)
    have hlt := Int.mul_lt_mul_of_pos_right hca hp
    simpa [Int.mul_assoc] using hlt
  have h3 : A * w1sq * (A + w1sq) < w1sq * (A + w1sq) * (A + w2sq) := by
    have hp : 0 < w1sq * (A + w1sq) := Int.mul_pos hw1 (by omega)
    have hlt : A < A + w2sq := by omega
    have hm := Int.mul_lt_mul_of_pos_left hlt hp
    have hL : w1sq * (A + w1sq) * A = A * w1sq * (A + w1sq) := by ac_rfl
    omega
  have h4 : A * w2sq * (A + w2sq) < w2sq * (A + w1sq) * (A + w2sq) := by
    have hp : 0 < w2sq * (A + w2sq) := Int.mul_pos hw2 (by omega)
    have hlt : A < A + w1sq := by omega
    have hm := Int.mul_lt_mul_of_pos_left hlt hp
    have hL : w2sq * (A + w2sq) * A = A * w2sq * (A + w2sq) := by ac_rfl
    have hR : w2sq * (A + w2sq) * (A + w1sq) = w2sq * (A + w1sq) * (A + w2sq) := by ac_rfl
    omega
  have hexp :
      (w1sq + w2sq) * (A + w1sq) * (A + w2sq) =
      w1sq * (A + w1sq) * (A + w2sq) + w2sq * (A + w1sq) * (A + w2sq) := by
    rw [Int.add_mul, Int.add_mul]
  omega
