-- Prove2me | solution 2 for NaturalProofs.MCircuit.gate1_eval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:38:18.758266+00:00
-- url     : https://prove2.me/submissions/29466dd1-cbf2-4e2b-b1fe-fae6f9e729a2

module
public import Definitions.hex_ed.hex_71.Def_NaturalProofs_Defs
public import Definitions.hex_c3.hex_41.Def_NaturalProofs_Circuits
set_option autoImplicit true
@[expose] public section
public section
open NaturalProofs
variable {α β γ δ : Type}
open NaturalProofs.MCircuit
theorem solution (g : Gate α) (x : α → Bool) (u : Unit) :
    (gate1 g).eval x u = g.eval x [] := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
