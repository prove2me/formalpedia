-- Prove2me | solution 1 for YMGWWPhase.fact_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:48:42.009699+00:00
-- url     : https://prove2.me/submissions/417ae17b-c95c-403d-8ee3-51ef1410a97b

import Definitions.hex_f4.hex_81.Def_GWWPhaseCerts_8CMRGR

open YMGWWPhase

theorem solution (n : Nat) : fact n >= 1 := by
  induction n with
  | zero => simp [fact]
  | succ k ih =>
    simp only [fact]
    have h : (k + 1) * fact k >= 1 * 1 := Nat.mul_le_mul (by omega) ih
    omega
