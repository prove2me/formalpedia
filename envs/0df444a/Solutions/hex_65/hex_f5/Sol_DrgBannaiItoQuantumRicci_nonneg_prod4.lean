-- Prove2me | solution 1 for DrgBannaiItoQuantumRicci.nonneg_prod4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:57:13.350811+00:00
-- url     : https://prove2.me/submissions/39b9dc7f-b294-4995-a12d-2931d7b4bb0a

import Mathlib

theorem solution {a b c d : Int} (ha : a ≥ 0) (hb : b ≥ 0) (hc : c ≥ 0) (hd : d ≥ 0) :
    a * b * c * d ≥ 0 := by
  have := mul_nonneg (mul_nonneg (mul_nonneg ha hb) hc) hd
  exact this
