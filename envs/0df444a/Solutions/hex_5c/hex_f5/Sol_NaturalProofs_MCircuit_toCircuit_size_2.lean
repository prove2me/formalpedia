-- Prove2me | solution 2 for NaturalProofs.MCircuit.toCircuit_size
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:23:43.882621+00:00
-- url     : https://prove2.me/submissions/460ffc49-378f-484c-9b4c-00ecec2c3044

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
