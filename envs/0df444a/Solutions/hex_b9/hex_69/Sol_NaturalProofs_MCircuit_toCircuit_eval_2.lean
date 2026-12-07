-- Prove2me | solution 2 for NaturalProofs.MCircuit.toCircuit_eval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:42:28.281773+00:00
-- url     : https://prove2.me/submissions/3923ea67-f7c0-4874-9ff1-e60df91d5031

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
