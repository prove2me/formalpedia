-- Prove2me | solution 1 for LatinSquareMOLSSNFCore.t03_top_distance_perron
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:10:51.467678+00:00
-- url     : https://prove2.me/submissions/5794a2fc-f28c-43dc-899c-d09cd1ec10f2

import Definitions.hex_74.hex_3d.Def_LatinSquareMOLSSNFCore_982R6P

open LatinSquareMOLSSNFCore

theorem solution (n : Nat) (hn : 2 ≤ n) :
    2 * (n * n) - 2 - 3 * (n - 1) = distTopFactor n := by
  unfold distTopFactor
  cases n with
  | zero => omega
  | succ m =>
    have h1 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by simp [Nat.add_mul, Nat.mul_add]; omega
    have h2 : (m + 1 - 1) * (2 * (m + 1) - 1) = m * (2 * m) + m := by
      have ha : m + 1 - 1 = m := by omega
      have hb : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [ha, hb, Nat.mul_add, Nat.mul_one]
    have h3 : m * (2 * m) = 2 * (m * m) := by
      rw [Nat.two_mul, Nat.mul_add, Nat.two_mul]
    rw [h1, h2, h3]
    omega
