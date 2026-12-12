-- Prove2me | solution 1 for UnconditionalPebbling.natSum_single
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:58:18.703667+00:00
-- url     : https://prove2.me/submissions/1889c361-cfb5-4038-8fc8-fa12722452cd

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV
import Theorems.hex_f3.hex_48.Thm_UnconditionalPebbling_natSum_congr
import Theorems.hex_67.hex_b5.Thm_UnconditionalPebbling_natSum_zero

open UnconditionalPebbling

theorem solution (n j v : Nat) (hj : j < n) :
    natSum n (fun i => if i = j then v else 0) = v := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero j hj)
  | succ k ih =>
    simp only [natSum]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · have hne : k ≠ j := Nat.ne_of_gt hlt
      simp only [hne, ↓reduceIte, Nat.add_zero]
      exact ih hlt
    · simp only [↓reduceIte]
      have hz : natSum j (fun i => if i = j then v else 0) = 0 := by
        rw [natSum_congr (g := fun _ => 0) (fun i hi => by
          have : i ≠ j := Nat.ne_of_lt hi
          simp [this])]
        exact natSum_zero j
      rw [hz, Nat.zero_add]
