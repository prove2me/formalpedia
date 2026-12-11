-- Prove2me | solution 1 for QuantumEcology.T29_universal_construction_trace
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T11:20:01.300904+00:00
-- url     : https://prove2.me/submissions/6cf314b2-8db2-4876-8b37-402ab1963a0e

import Mathlib.Tactic

theorem solution (d : Int) :
    d * 1 + d * (d - 1) * 1 = d * d := by ring
