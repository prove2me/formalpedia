-- Prove2me | solution 1 for QuantumSpreadPT.thm7_exact_n4_and_n5_four_tier_spread_inequalities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:04:20.631204+00:00
-- url     : https://prove2.me/submissions/8bc94ecc-982c-4306-8788-a4b869785607

import Definitions.hex_bd.hex_ac.Def_QuantumSpreadPhaseTransitionCore_9RJV71

open QuantumSpreadPT QuantumSpreadPT.ZG QuantumSpreadPT.ZQ

theorem solution :
    (17 < 20 ∧ (20 - 12) * (20 - 12) < 64 * 2 ∧ 64 * 2 < (24 - 12) * (24 - 12)) ∧
    (28 < 33 ∧ (33 - 20) * (33 - 20) < 64 * 5 ∧ 64 * 5 < (40 - 20) * (40 - 20)) := by
  decide
