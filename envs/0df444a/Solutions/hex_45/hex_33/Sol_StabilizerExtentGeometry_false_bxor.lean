-- Prove2me | solution 1 for StabilizerExtentGeometry.false_bxor
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:05:21.211228+00:00
-- url     : https://prove2.me/submissions/dda6f3ad-4086-4c76-952b-47b77c1673fe

import Mathlib.Tactic

theorem solution (a : Bool) : xor false a = a := by
  cases a <;> rfl
