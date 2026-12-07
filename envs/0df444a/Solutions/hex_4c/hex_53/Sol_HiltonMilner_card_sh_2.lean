-- Prove2me | solution 2 for HiltonMilner.card_sh
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:29:04.315485+00:00
-- url     : https://prove2.me/submissions/4790a8b7-f4b9-49ff-a15b-efe118e9d407

module
public import Mathlib
public import Definitions.hex_48.hex_de.Def_HiltonMilnerLib_Shift
set_option autoImplicit true
@[expose] public section
public section
open Finset
open HiltonMilner
theorem solution (y z : ℕ) (𝒜 : Finset (Finset ℕ)) : #(sh y z 𝒜) = #𝒜 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
