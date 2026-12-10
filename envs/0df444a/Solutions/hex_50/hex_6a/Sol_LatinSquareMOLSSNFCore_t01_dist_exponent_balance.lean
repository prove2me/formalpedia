-- Prove2me | solution 1 for LatinSquareMOLSSNFCore.t01_dist_exponent_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:10:17.946056+00:00
-- url     : https://prove2.me/submissions/660cb7ea-fdf8-48b4-b906-6c250781310f

import Definitions.hex_74.hex_3d.Def_LatinSquareMOLSSNFCore_982R6P

open LatinSquareMOLSSNFCore

theorem solution (n : Nat) (hn : 2 ≤ n) :
    distUnitExp n + distMidExp n + 1 = n * n := by
  unfold distUnitExp distMidExp
  have h1 : (n - 1) * (n - 2) + 3 * (n - 1) = (n - 1) * ((n - 2) + 3) := by
    rw [Nat.mul_add, Nat.mul_comm (n - 1) 3]
  rw [h1]
  have h2 : n - 2 + 3 = n + 1 := by omega
  rw [h2]
  have h3 : (n - 1) * (n + 1) + 1 = n * n := by
    cases n with
    | zero => omega
    | succ m =>
      rw [Nat.succ_sub_one]
      have : m * (m + 1 + 1) + 1 = (m + 1) * (m + 1) := by
        simp [Nat.mul_add, Nat.add_mul]
        omega
      exact this
  exact h3
