-- Prove2me | solution 1 for QuantumEpidemiology.T33_rabi_root_bracketing
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:25:41.361364+00:00
-- url     : https://prove2.me/submissions/da200c23-ac4e-4bd5-a70e-83da7c2dff08

import Mathlib

theorem solution (c w : Int) (hc : 0 < c) (hw : 0 < w) :
    (c * c * c - 2 * c * c * c + 4 * c * (w * w) - 4 * c * (w * w) < 0) ∧
    (0 < 2 * (c * c * c) - 2 * (c * c * c) + 2 * c * (w * w) - c * (w * w)) := by
  have h : 0 < c * c * c := by positivity
  have h2 : 0 < c * (w * w) := by positivity
  constructor <;> nlinarith
