-- Prove2me | solution 1 for QuantumCoherenceGeometry.mio_all_d_variance_cauchy_schwarz_core
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:22:27.317321+00:00
-- url     : https://prove2.me/submissions/c832a53d-6431-423f-aebc-cd9b732ada49

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Int

theorem solution (d Z S : Int)
    (hcs : Z * Z ≤ d * S) :
    (Z * Z - S) * d ≤ (d - 1) * (Z * Z) ∧
    (d - 1) * (Z * Z) - (Z * Z - S) * d = d * S - Z * Z := by
  constructor <;> nlinarith
