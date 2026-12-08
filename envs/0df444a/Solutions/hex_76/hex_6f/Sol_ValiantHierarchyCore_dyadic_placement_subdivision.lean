-- Prove2me | solution 1 for ValiantHierarchyCore.dyadic_placement_subdivision
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:48:09.85043+00:00
-- url     : https://prove2.me/submissions/9bae0c6a-c481-49f9-b48a-95382872ebac

import Mathlib.Data.Nat.Basic

set_option autoImplicit false

theorem solution (k j : Nat) (hj : j < 2 ^ k) :
    2 * j < 2 ^ (k + 1) ∧ 2 * j + 1 < 2 ^ (k + 1) ∧ 2 * j ≠ 2 * j + 1 := by
  rw [Nat.pow_succ]
  omega

