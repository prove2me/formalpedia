-- Prove2me | solution 1 for TorusFiniteDiffCore.sumUpTo_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:36:12.488596+00:00
-- url     : https://prove2.me/submissions/8ce49056-82f0-4403-96b9-3a26e11acfd5

import Definitions.hex_0e.hex_5f.Def_TorusFiniteDiffCore_8YK9DC

open TorusFiniteDiffCore

theorem solution (n : Nat) (f : Nat → Int) (h : ∀ j, j < n → f j = 0) :
    sumUpTo n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sumUpTo
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]
    omega
