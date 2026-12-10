-- Prove2me | solution 1 for QuantumImmunology.T19_hadamard_det_gap_d2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:26:30.42148+00:00
-- url     : https://prove2.me/submissions/7177341f-1207-4887-9df5-5e49169bf44b

import Mathlib.Tactic

theorem solution (a d b c : Int) :
    a * d - (a * d - (b * b + c * c)) = b * b + c * c ∧ 0 ≤ b * b + c * c := by
  constructor
  · ring
  · nlinarith [mul_self_nonneg b, mul_self_nonneg c]
