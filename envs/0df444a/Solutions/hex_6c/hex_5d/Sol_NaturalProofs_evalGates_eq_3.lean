-- Prove2me | solution 3 for NaturalProofs.evalGates_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:05:12.307014+00:00
-- url     : https://prove2.me/submissions/9384655e-c0e1-4b07-ab8e-984e852f2ace

module
public import Definitions.hex_ed.hex_71.Def_NaturalProofs_Defs
public import Definitions.hex_c3.hex_41.Def_NaturalProofs_Circuits
set_option autoImplicit true
@[expose] public section
public section
open NaturalProofs
variable {α β γ δ : Type}
theorem solution (x : α → Bool) (gs : List (Gate α)) :
    evalGates x gs = evalFrom x [] gs := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold evalGates; try unfold evalFrom; first | rfl | ring | abel | norm_num | simp_all | grind)
