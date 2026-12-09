-- Prove2me | solution 1 for NDLEnergy.cert_sp4_3_exact_energy_bounds
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T15:01:05.746945+00:00
-- url     : https://prove2.me/submissions/69ebd5af-ddf7-437f-8858-08f4a5a80ee4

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
