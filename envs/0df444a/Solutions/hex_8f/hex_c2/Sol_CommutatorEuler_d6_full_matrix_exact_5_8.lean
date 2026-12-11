-- Prove2me | solution 1 for CommutatorEuler.d6_full_matrix_exact_5_8
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:19:37.217743+00:00
-- url     : https://prove2.me/submissions/23d63e27-deb1-4545-ad1e-5ffa76be3eae

import Definitions.hex_a6.hex_4b.Def_CommutatorEuler_824AEH

open CommutatorEuler

theorem solution :
    (8 * 1 * 700 = 5 * 1 * 1120) ∧
    (8 * (-19) * 6300 = 5 * (-19) * 10080) ∧
    (8 * 361 * 56700 = 5 * 361 * 90720) ∧
    (8 * (-1) * 525 = 5 * (-4) * 210) ∧
    (8 * 19 * 4725 = 5 * 76 * 1890) ∧
    (8 * 8 * 1575 = 5 * 64 * 315) ∧
    (8 * 1 * 105 = 5 * 1 * 168) ∧
    (8 * (-19) * 945 = 5 * (-19) * 1512) ∧
    (8 * (-2) * 315 = 5 * (-16) * 63) ∧
    (8 * 5 * 63 = 5 * 4 * 126) := by
  decide
