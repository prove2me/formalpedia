-- Prove2me | solution 1 for DrgBannaiItoQuantumRicci.nonneg_prod2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:57:18.004515+00:00
-- url     : https://prove2.me/submissions/5531e1e9-528b-459c-b298-5a7353e60a92

import Mathlib

theorem solution {a b : Int} (ha : a ≥ 0) (hb : b ≥ 0) : a * b ≥ 0 := by
  exact mul_nonneg ha hb
