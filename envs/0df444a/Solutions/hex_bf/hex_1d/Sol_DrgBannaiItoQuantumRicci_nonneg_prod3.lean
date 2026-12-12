-- Prove2me | solution 1 for DrgBannaiItoQuantumRicci.nonneg_prod3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:57:15.412321+00:00
-- url     : https://prove2.me/submissions/7e1a5257-f108-49bf-9613-b2b8e6ce4fd4

import Mathlib

theorem solution {a b c : Int} (ha : a ≥ 0) (hb : b ≥ 0) (hc : c ≥ 0) : a * b * c ≥ 0 := by
  exact mul_nonneg (mul_nonneg ha hb) hc
