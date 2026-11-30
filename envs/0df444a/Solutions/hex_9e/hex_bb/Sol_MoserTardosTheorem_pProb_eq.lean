-- Prove2me | solution 1 for MoserTardosTheorem.pProb_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:53:41.296934+00:00
-- url     : https://prove2.me/submissions/5ced74cf-eaf8-4fd8-acf3-6d6a89e71c21

module
public import Definitions.hex_62.hex_12.Def_MoserTardos_Main
public import Definitions.hex_fa.hex_29.Def_MoserTardosTheorem_Solution

set_option autoImplicit true
@[expose] public section
public section
open MoserTardosTheorem
open Finset
variable {ι α : Type*} {n : ℕ}
namespace MoserTardosTheorem
theorem _root_.solution {κ : Type*} [Fintype κ] [DecidableEq κ] [Fintype α] (Q : κ → α → ℝ)
    (S : (κ → α) → Prop) : pProb Q S = Pseudorandom.pProb Q S := rfl
end MoserTardosTheorem
