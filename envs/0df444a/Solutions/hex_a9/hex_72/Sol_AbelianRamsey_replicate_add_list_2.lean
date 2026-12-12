-- Prove2me | solution 2 for AbelianRamsey.replicate_add_list
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:21:59.848766+00:00
-- url     : https://prove2.me/submissions/8927268e-a4a6-446d-8f8c-b276b4ae51db

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution {α : Type} (a b : Nat) (x : α) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, List.replicate_succ, List.replicate_succ, ih]
    rfl
