-- Prove2me | solution 2 for ValiantHierarchyCore.dyadic_placement_subdivision
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:24:39.659179+00:00
-- url     : https://prove2.me/submissions/e1c7d605-9c76-4a90-8dd2-4f7ce5cba23a

import Definitions.hex_cd.hex_ec.Def_ValiantHierarchyCore_8VAS9J

open ValiantHierarchyCore

theorem solution (k j : Nat) (hj : j < 2 ^ k) :
    2 * j < 2 ^ (k + 1) ∧ 2 * j + 1 < 2 ^ (k + 1) ∧ 2 * j ≠ 2 * j + 1 := by
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  omega
