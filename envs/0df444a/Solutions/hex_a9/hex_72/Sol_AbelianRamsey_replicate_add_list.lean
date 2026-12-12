-- Prove2me | solution 1 for AbelianRamsey.replicate_add_list
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:19:42.596148+00:00
-- url     : https://prove2.me/submissions/04622050-1eac-4557-bee9-a57ce4c1f17c

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution {α : Type} (a b : Nat) (x : α) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_add, List.replicate_succ, ih, List.replicate_succ, List.cons_append]
