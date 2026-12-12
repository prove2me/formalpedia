-- Prove2me | solution 1 for AbelianRamsey.listWt_append
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:20:32.895633+00:00
-- url     : https://prove2.me/submissions/2649f8ba-fc52-48f2-8f53-9daca65f1133

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution (u v : List Bool) : listWt (u ++ v) = listWt u + listWt v := by
  let f (n : Nat) (b : Bool) := n + if b then 1 else 0
  have shift (a b : Nat) : v.foldl f (a + b) = a + v.foldl f b := by
    induction v generalizing b with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons]
      rw [show f (a + b) x = a + f b x by simp [f, Nat.add_assoc]]
      exact ih (f b x)
  change (u ++ v).foldl f 0 = u.foldl f 0 + v.foldl f 0
  rw [List.foldl_append]
  exact shift (u.foldl f 0) 0
