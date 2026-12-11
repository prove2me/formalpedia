-- Prove2me | solution 1 for YM190.add_le_add_c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:46:25.971589+00:00
-- url     : https://prove2.me/submissions/c1a870a6-950b-4676-847f-145b42933aa2

import Mathlib

theorem solution {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by omega
