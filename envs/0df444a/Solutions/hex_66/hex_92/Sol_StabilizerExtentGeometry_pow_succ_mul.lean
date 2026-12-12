-- Prove2me | solution 1 for StabilizerExtentGeometry.pow_succ_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:01:54.403575+00:00
-- url     : https://prove2.me/submissions/27831d3c-f4c3-491d-a535-0fe48ae7e18f

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A

open StabilizerExtentGeometry

theorem solution (b n : Nat) (hn : 1 ≤ n) : b ^ n = b * b ^ (n - 1) := by
  cases n with
  | zero => contradiction
  | succ m =>
    simp only [Nat.add_sub_cancel, Nat.pow_succ]
    exact Nat.mul_comm _ _
