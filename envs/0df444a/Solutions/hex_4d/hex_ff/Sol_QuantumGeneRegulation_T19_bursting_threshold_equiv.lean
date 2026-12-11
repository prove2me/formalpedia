-- Prove2me | solution 1 for QuantumGeneRegulation.T19_bursting_threshold_equiv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:06:03.528409+00:00
-- url     : https://prove2.me/submissions/7de1a94f-a792-4d3c-86b1-fc70f8ed4649

import Mathlib.Tactic

theorem solution (A g d : Int) :
    (A * ((A + 2 * g) * (A + 2 * g + 2)) + (A - 2) * (d * d) < 0) ↔
     (A * ((A + 2 * g) * (A + 2 * g + 2)) < (2 - A) * (d * d)) := by
  constructor <;> intro h <;> nlinarith
