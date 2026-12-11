-- Prove2me | solution 1 for LrsStructureRecovery.T04_overbeck_lrs_strict_defect
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:11:41.854225+00:00
-- url     : https://prove2.me/submissions/fc6ac1dc-0ecb-415e-a87b-88e8ddf11c31

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open LrsStructureRecovery

theorem solution (ell k t : Nat) (ht : ell ≤ t) (hk : ell < k) :
    0 < (t + 1 - ell) * (k - ell) := Nat.mul_pos (by omega) (by omega)
