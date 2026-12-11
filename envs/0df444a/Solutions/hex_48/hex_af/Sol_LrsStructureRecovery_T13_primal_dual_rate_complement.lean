-- Prove2me | solution 1 for LrsStructureRecovery.T13_primal_dual_rate_complement
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:14:42.921908+00:00
-- url     : https://prove2.me/submissions/737d3816-46b9-4e34-bff5-8e4dac02bb9b

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem solution (n k : Nat) (hhigh : n < 2 * k) (hkn : k ≤ n) :
    n - k < k ∧ (n - k) + k = n := by omega
