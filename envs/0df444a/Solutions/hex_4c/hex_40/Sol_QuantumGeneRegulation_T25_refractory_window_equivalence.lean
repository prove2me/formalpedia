-- Prove2me | solution 1 for QuantumGeneRegulation.T25_refractory_window_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:06:01.555847+00:00
-- url     : https://prove2.me/submissions/b072b11b-2009-4f35-84ef-145ef0cb5eab

import Mathlib.Tactic

theorem solution (A d : Int) :
    2 * (A * A - d * d) - A * (A * A + d * d) =
     A * A * (2 - A) - d * d * (2 + A) := by ring
