-- Prove2me | solution 1 for CommutatorEuler.strict_interlacing_z6_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:19:20.551507+00:00
-- url     : https://prove2.me/submissions/2baee4d4-9d51-4de2-8629-de4d3bbb0f7c

import Definitions.hex_a6.hex_4b.Def_CommutatorEuler_824AEH

open CommutatorEuler

theorem solution :
    let rO := fun (n d : Int) => 112 * n * n * n - 3780 * n * n * d + 2250 * n * d * d - 40 * d * d * d
    let rU := fun (n d : Int) => 14 * n * n * n - 540 * n * n * d + 375 * n * d * d - 8 * d * d * d
    (rO 0 1 < 0) ∧ (rO 1 50 > 0) ∧ (rO 1 2 > 0) ∧ (rO 3 5 < 0) ∧ (rO 33 1 < 0) ∧ (rO 35 1 > 0) ∧
    (rU 1 50 < 0) ∧ (rU 1 2 > 0) ∧ (rU 3 5 > 0) ∧ (rU 7 10 < 0) ∧ (rU 35 1 < 0) ∧ (rU 40 1 > 0) := by
  decide
