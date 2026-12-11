-- Prove2me | solution 1 for LrsStructureRecovery.T03_overbeck_lrs_defect_factorization
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:11:42.872586+00:00
-- url     : https://prove2.me/submissions/1b1804e4-f8d8-4936-8f0f-7493c7ee360d

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open LrsStructureRecovery

theorem solution (ell k t : Nat) (ht : ell ≤ t) (hk : ell ≤ k) :
    (t + 1) * k - (ell * k + ell * (t - ell + 1)) = (t + 1 - ell) * (k - ell) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le ht
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hk
  have e1 : ell + a - ell + 1 = a + 1 := by omega
  have e2 : ell + a + 1 - ell = a + 1 := by omega
  have e3 : ell + b - ell = b := by omega
  rw [e1, e2, e3]
  have : (ell + a + 1) * (ell + b) = (ell * (ell + b) + ell * (a + 1)) + (a + 1) * b := by ring
  rw [this]; omega
