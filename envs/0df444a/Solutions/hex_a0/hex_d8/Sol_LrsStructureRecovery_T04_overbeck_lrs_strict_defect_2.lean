-- Prove2me | solution 2 for LrsStructureRecovery.T04_overbeck_lrs_strict_defect
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:23:09.856001+00:00
-- url     : https://prove2.me/submissions/eccf71cf-bb06-4db7-9f4b-4c6852989273

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem solution (ell k t : Nat) (ht : ell ≤ t) (hk : ell < k) :
    0 < (t + 1 - ell) * (k - ell) := by
  have h1 : 0 < t + 1 - ell := by omega
  have h2 : 0 < k - ell := by omega
  exact Nat.mul_pos h1 h2
