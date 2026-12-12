-- Prove2me | solution 1 for StabilizerExtentGeometry.pow_add2_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:02:05.806639+00:00
-- url     : https://prove2.me/submissions/d6426c11-3a71-494d-bb3c-a46abdb50773

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A

open StabilizerExtentGeometry

theorem solution (b n : Nat) (hn : 2 ≤ n) : b ^ n = (b * b) * b ^ (n - 2) := by
  cases n with
  | zero => contradiction
  | succ m =>
    cases m with
    | zero => contradiction
    | succ r =>
      have hsub : r + 2 - 2 = r := by omega
      rw [hsub, Nat.pow_succ, Nat.pow_succ]
      ac_rfl
