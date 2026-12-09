-- Prove2me | solution 2 for NDLEnergy.cert_sp4_3_exact_energy_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:05:03.182817+00:00
-- url     : https://prove2.me/submissions/d5f75ebe-d785-4ab5-9fee-d67e8504169e

import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM

open NDLEnergy

theorem solution :
    (3 ^ 4 - 1) / 2 = 40 ∧
    2 * (40 - 1) - 27 = 51 ∧
    15 + 24 = 39 ∧
    24 - 15 = 9 ∧
    40 * (27 * 1 + 12 * 4) * 867 = 1000 * (51 * 51) ∧
    9 * 867 < 8 * 1000 ∧
    1000 * (8 * 39 * 39) < (9 * 39 * 39 + 16 * 40) * 867 ∧
    (51 + 15 * 5 + 24 * 1) * 17 = 50 * 51 ∧
    -- Exact 4-term Kantorovich identity: 4*2*E2 = 9 + 16*R - 16*(S - 3/4)^2 cleared by 51^2
    8 * (40 * 75) = 9 * (51 * 51) + 16 * 40 - (4 * 40 - 3 * 51) * (4 * 40 - 3 * 51) := by
  decide
