-- Prove2me | solution 1 for MoserTardosTheorem.pE_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:37:29.600074+00:00
-- url     : https://prove2.me/submissions/112b4434-868a-498c-98d6-442158cbfb36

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
theorem _root_.solution {κ : Type*} [Fintype κ] [DecidableEq κ] [Fintype α] (Q : κ → α → ℝ) (f : (κ → α) → ℝ) :
    pE Q f = Pseudorandom.pE Q f := rfl
end MoserTardosTheorem
