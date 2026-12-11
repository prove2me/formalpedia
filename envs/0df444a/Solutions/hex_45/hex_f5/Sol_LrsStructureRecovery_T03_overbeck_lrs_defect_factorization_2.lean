-- Prove2me | solution 2 for LrsStructureRecovery.T03_overbeck_lrs_defect_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:22:53.18114+00:00
-- url     : https://prove2.me/submissions/ffada775-8ae9-4b6b-94a3-b296e4669ec9

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem solution (ell k t : Nat) (ht : ell ≤ t) (hk : ell ≤ k) :
    (t + 1) * k - (ell * k + ell * (t - ell + 1)) = (t + 1 - ell) * (k - ell) := by
  have h1 : (t + 1 - ell) * (k - ell) + (ell * k + ell * (t - ell + 1)) = (t + 1) * k := by
    have ha : t + 1 - ell = (t - ell) + 1 := by omega
    rw [ha]
    have hmul1 : ((t - ell) + 1) * (k - ell) + ((t - ell) + 1) * ell = ((t - ell) + 1) * k := by
      rw [← Nat.mul_add]
      have hke : k - ell + ell = k := by omega
      rw [hke]
    have hmul2 : ((t - ell) + 1) * ell = ell * (t - ell + 1) := Nat.mul_comm _ _
    have hmul3 : ((t - ell) + 1) * k + ell * k = (t + 1) * k := by
      rw [← Nat.add_mul]
      have hte : t - ell + 1 + ell = t + 1 := by omega
      rw [hte]
    omega
  omega
