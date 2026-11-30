-- Prove2me | solution 1 for ENNReal.one_le_toReal
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T12:58:18.939835+00:00
-- url     : https://prove2.me/submissions/4bf6e89e-350c-4ab7-8b4a-066624540565

import Mathlib

open ENNReal

set_option autoImplicit false

theorem solution {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p ≠ ⊤) : 1 ≤ p.toReal := by
  have h1 : ENNReal.ofReal 1 ≤ p := by simpa using hp1
  exact (ENNReal.ofReal_le_iff_le_toReal hp2).mp h1
