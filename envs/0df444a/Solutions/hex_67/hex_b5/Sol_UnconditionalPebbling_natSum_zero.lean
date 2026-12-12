-- Prove2me | solution 1 for UnconditionalPebbling.natSum_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:57:50.959055+00:00
-- url     : https://prove2.me/submissions/14df5266-eb95-4a06-ba95-d28d25878620

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV

open UnconditionalPebbling

theorem solution (n : Nat) : natSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [natSum, ih]
