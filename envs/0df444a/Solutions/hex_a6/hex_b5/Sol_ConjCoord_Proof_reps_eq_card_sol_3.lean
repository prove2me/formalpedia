-- Prove2me | solution 3 for ConjCoord.Proof.reps_eq_card_sol
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:22:14.854546+00:00
-- url     : https://prove2.me/submissions/4d15071e-f2a2-4959-b455-ce00f84ff6ab

module
public import Definitions.hex_07.hex_73.Def_ConjCoord_Defs
public import Definitions.hex_c7.hex_42.Def_ConjCoord_Reps
set_option autoImplicit true
@[expose] public section
public section
open Finset
open ConjCoord ConjCoord.Proof
theorem solution (a b c n : ℕ) : reps a b c n = (sol a b c n).card := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold reps; try unfold sol; try unfold card; first | rfl | omega | ring | norm_num | simp_all | grind)
