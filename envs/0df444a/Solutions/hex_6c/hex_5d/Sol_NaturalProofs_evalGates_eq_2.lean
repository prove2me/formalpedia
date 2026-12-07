-- Prove2me | solution 2 for NaturalProofs.evalGates_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:16:12.509585+00:00
-- url     : https://prove2.me/submissions/e2cfc478-eaf9-4ad1-ba78-15f93efd37bb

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
