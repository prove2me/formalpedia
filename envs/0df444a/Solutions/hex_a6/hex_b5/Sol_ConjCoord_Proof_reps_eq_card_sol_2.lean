-- Prove2me | solution 2 for ConjCoord.Proof.reps_eq_card_sol
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:28:04.379629+00:00
-- url     : https://prove2.me/submissions/1ebc905f-de13-4e1e-b29f-d8ee8ee91716

module
public import Definitions.hex_07.hex_73.Def_ConjCoord_Defs
public import Definitions.hex_c7.hex_42.Def_ConjCoord_Reps
set_option autoImplicit true
@[expose] public section
public section
open Finset
open ConjCoord ConjCoord.Proof
theorem solution (a b c n : ℕ) : reps a b c n = (sol a b c n).card := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
