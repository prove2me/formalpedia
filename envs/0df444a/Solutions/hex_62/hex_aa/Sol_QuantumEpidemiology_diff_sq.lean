-- Prove2me | solution 1 for QuantumEpidemiology.diff_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:21:57.757712+00:00
-- url     : https://prove2.me/submissions/0f2b4a3f-10aa-4a31-b57e-e426b35ac1f8

import Mathlib.Tactic

theorem solution (x y : Int) : x * x - y * y = (x - y) * (x + y) := by ring
