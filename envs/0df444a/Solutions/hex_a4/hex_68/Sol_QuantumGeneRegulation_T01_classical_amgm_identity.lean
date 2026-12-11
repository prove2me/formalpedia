-- Prove2me | solution 1 for QuantumGeneRegulation.T01_classical_amgm_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:58:52.895489+00:00
-- url     : https://prove2.me/submissions/c961cc48-9d96-47cc-b8e8-9a051ca4d3e5

import Mathlib.Tactic.Ring
theorem solution (a : Int) :
    (a + 1) * (a + 1) - 4 * a = (a - 1) * (a - 1) := by ring
