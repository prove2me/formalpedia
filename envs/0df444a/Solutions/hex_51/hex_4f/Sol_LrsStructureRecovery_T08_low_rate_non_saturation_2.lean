-- Prove2me | solution 2 for LrsStructureRecovery.T08_low_rate_non_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:23:56.92143+00:00
-- url     : https://prove2.me/submissions/32a448d3-2d32-4d66-9708-abf894e03b6b

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem solution (n ell k : Nat)
    (hns : ell * (k + 1) < n) (hk : ell < k) :
    ell * k + ell < n ∧ ell * k + ell < (ell + 1) * k := by
  have h1 : ell * k + ell = ell * (k + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
  have h2 : ell * k + ell < (ell + 1) * k := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  exact ⟨by omega, h2⟩
