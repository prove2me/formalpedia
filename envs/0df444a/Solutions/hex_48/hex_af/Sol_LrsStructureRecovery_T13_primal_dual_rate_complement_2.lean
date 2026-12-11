-- Prove2me | solution 2 for LrsStructureRecovery.T13_primal_dual_rate_complement
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:25:11.586844+00:00
-- url     : https://prove2.me/submissions/0c52f9cc-96cc-41fd-887c-c2fe756474f7

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem solution (n k : Nat) (hhigh : n < 2 * k) (hkn : k ≤ n) :
    n - k < k ∧ (n - k) + k = n :=
  ⟨by omega, by omega⟩
