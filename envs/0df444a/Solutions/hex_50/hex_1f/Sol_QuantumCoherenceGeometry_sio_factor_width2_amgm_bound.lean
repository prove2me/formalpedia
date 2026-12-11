-- Prove2me | solution 1 for QuantumCoherenceGeometry.sio_factor_width2_amgm_bound
-- status  : ACCEPTED   (prove)
-- author  : @edwardc
-- created : 2026-12-11T12:24:48.16588+00:00
-- url     : https://prove2.me/submissions/9375c17f-9b5b-4718-b9c5-a903bc6954fe

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
set_option autoImplicit false

theorem solution (wab wba : Int) :
    (wab + wba) * (wab + wba) - 4 * wab * wba = (wab - wba) * (wab - wba) ∧
    4 * wab * wba ≤ (wab + wba) * (wab + wba) := by
  constructor
  · ring
  · nlinarith [sq_nonneg (wab - wba)]
