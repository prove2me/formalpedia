-- Prove2me | solution 1 for QuantumInertia.thm7_three_tier_strict_separation_inequalities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T21:35:10.526089+00:00
-- url     : https://prove2.me/submissions/d3de63c4-ca12-455d-b3d4-c9c0c0aa9708

import Definitions.hex_0f.hex_ec.Def_QuantumInertiaCore_9XBB64

open QuantumInertia QuantumInertia.ZG

theorem solution :
    (2 < 3 ∧ 3 < 4) ∧
    (4 < 5 ∧ 5 < 6) ∧
    (14 < 18 ∧ 18 < 21 ∧ 21 ≤ 24) := by
  decide
