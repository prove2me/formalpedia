-- Prove2me | solution 1 for MitoTwoBandCubicHopfieldCert.hopfield_weight_normalization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:25:24.308192+00:00
-- url     : https://prove2.me/submissions/692ca88b-34a7-4d0b-bf2f-3dcd79044853

import Definitions.hex_ce.hex_95.Def_MitoTwoBandCubicHopfieldCert_90TT9X

open MitoTwoBandCubicHopfieldCert

theorem solution (D1 D2 A1 A2 : Int)
    (hD1 : 0 < D1) (hD2 : 0 < D2) (hA1 : 0 <= A1) (hA2 : 0 <= A2) :
    0 < D1 * D2 + A1 * D2 + A2 * D1 /\
    D1 * D2 <= D1 * D2 + A1 * D2 + A2 * D1 := by
  have h1 : 0 < D1 * D2 := Int.mul_pos hD1 hD2
  have h2 : 0 <= A1 * D2 := Int.mul_nonneg hA1 (by omega)
  have h3 : 0 <= A2 * D1 := Int.mul_nonneg hA2 (by omega)
  exact ⟨by omega, by omega⟩
