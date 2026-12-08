-- Prove2me | solution 3 for NaturalProofs.MCircuit.toCircuit_eval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:06:04.507997+00:00
-- url     : https://prove2.me/submissions/581608fc-1a78-428e-99ca-10dd5c8ea1d0

module
public import Definitions.hex_ed.hex_71.Def_NaturalProofs_Defs
public import Definitions.hex_c3.hex_41.Def_NaturalProofs_Circuits
set_option autoImplicit true
@[expose] public section
public section
open NaturalProofs
variable {α β γ δ : Type}
open NaturalProofs.MCircuit
theorem solution (C : MCircuit α γ) (c : γ) (x : α → Bool) :
    (C.toCircuit c).eval x = C.eval x c := by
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
  | (try unfold C.toCircuit; try unfold eval; try unfold C.eval; first | rfl | ring | abel | norm_num | simp_all | grind)
