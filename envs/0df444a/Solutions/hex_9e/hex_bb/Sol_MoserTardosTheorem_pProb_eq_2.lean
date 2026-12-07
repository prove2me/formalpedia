-- Prove2me | solution 2 for MoserTardosTheorem.pProb_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:15:10.093344+00:00
-- url     : https://prove2.me/submissions/f7d12c42-1c77-4c66-876d-123b7849276b

module
public import Definitions.hex_62.hex_12.Def_MoserTardos_Main
public import Definitions.hex_fa.hex_29.Def_MoserTardosTheorem_Solution
set_option autoImplicit true
@[expose] public section
public section
open MoserTardosTheorem
open Finset
variable {ι α : Type*} {n : ℕ}
theorem solution {κ : Type*} [Fintype κ] [DecidableEq κ] [Fintype α] (Q : κ → α → ℝ)
    (S : (κ → α) → Prop) : pProb Q S = Pseudorandom.pProb Q S := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
