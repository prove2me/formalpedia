-- Prove2me | solution 1 for YMGWWPhase.bessel_factorial_dominance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:49:10.0383+00:00
-- url     : https://prove2.me/submissions/9af635d7-a950-4cbb-90ad-7f281c94393b

import Definitions.hex_f4.hex_81.Def_GWWPhaseCerts_8CMRGR

open YMGWWPhase

theorem solution (m r : Nat) : fact m * fact r <= fact (m + r) := by
  induction m with
  | zero => simp [fact]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [fact]
    have h1 : (k + 1) * fact k * fact r = (k + 1) * (fact k * fact r) := Nat.mul_assoc _ _ _
    rw [h1]
    exact Nat.mul_le_mul (by omega) ih
