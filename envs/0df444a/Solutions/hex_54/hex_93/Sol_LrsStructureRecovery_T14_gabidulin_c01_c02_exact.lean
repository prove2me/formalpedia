-- Prove2me | solution 1 for LrsStructureRecovery.T14_gabidulin_c01_c02_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:14:26.146485+00:00
-- url     : https://prove2.me/submissions/bc022239-1bf1-4414-a160-ba0d28650ae3

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem solution :
    (min 6 (2 * 2) - (2 + 1) = 1 ∧ min 6 (3 * 2) - (2 + 2) = 2) ∧
    (min 6 (2 * 3) - (3 + 1) = 2 ∧ min 6 (3 * 3) - (3 + 2) = 1) := by decide
