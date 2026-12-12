-- Prove2me | solution 2 for AbelianRamsey.listWt_append
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:21:43.308954+00:00
-- url     : https://prove2.me/submissions/4de62c5b-54f4-469d-94b3-67f12d1fb7fc

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution (u v : List Bool) : listWt (u ++ v) = listWt u + listWt v := by
  unfold listWt
  rw [List.foldl_append]
  have aux : ∀ (l : List Bool) (a : Nat), l.foldl (fun acc b => acc + if b then 1 else 0) a =
      a + l.foldl (fun acc b => acc + if b then 1 else 0) 0 := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x xs ih =>
      intro a
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (a + if x then 1 else 0), ih (if x then 1 else 0)]
      omega
  exact aux v _
