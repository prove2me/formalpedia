-- Prove2me | solution 1 for LrsStructureRecovery.T08_low_rate_non_saturation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:25:12.360917+00:00
-- url     : https://prove2.me/submissions/8dd4f307-a68d-4368-b04e-8925b5f1496e

import Mathlib.Tactic
import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N
open LrsStructureRecovery
theorem solution (n ell k : Nat) (hns : ell * (k + 1) < n) (hk : ell < k) :
    ell * k + ell < n ∧ ell * k + ell < (ell + 1) * k := by
  constructor
  · nlinarith
  · nlinarith
