-- Prove2me | solution 1 for QuantumChemotaxis.T13_resonant_saturation_invariant_value
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T06:56:47.80158+00:00
-- url     : https://prove2.me/submissions/c8d014bb-50ba-4e92-aaa5-03dcd37509ea

import Mathlib

theorem solution (A : Int) :
    A * (A * A) + 2 * (A * A) = (A * A) * (A + 2) ∧ (2 : Int) * 3 = 2 * (1 + 2) := by
  constructor <;> ring
