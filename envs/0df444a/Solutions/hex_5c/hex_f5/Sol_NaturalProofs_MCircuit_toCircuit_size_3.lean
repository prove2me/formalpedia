-- Prove2me | solution 3 for NaturalProofs.MCircuit.toCircuit_size
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:04:13.796837+00:00
-- url     : https://prove2.me/submissions/c05c5e18-4c9e-4009-b041-7a532c17c68b

module
public import Definitions.hex_ed.hex_71.Def_NaturalProofs_Defs
public import Definitions.hex_c3.hex_41.Def_NaturalProofs_Circuits
set_option autoImplicit true
@[expose] public section
public section
open NaturalProofs
variable {α β γ δ : Type}
open NaturalProofs.MCircuit
theorem solution (C : MCircuit α γ) (c : γ) : (C.toCircuit c).size = C.size := by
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
  | (try unfold C.toCircuit; try unfold size; try unfold C.size; first | rfl | ring | abel | norm_num | simp_all | grind)
