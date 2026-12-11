-- Prove2me | solution 1 for LrsStructureRecovery.T18_shortening_c10_c11_c12_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:13:17.93282+00:00
-- url     : https://prove2.me/submissions/4994d983-1210-4d9a-ba8d-626409eea566

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem solution :
    (3 + 1 + 1 = 5 ∧ 5 < 2 * 3) ∧
    (2 + 1 + 0 = 3 ∧ 3 < 2 * 2) ∧
    (4 + 1 + 2 = 7 ∧ 7 < 2 * 4) := by decide
