-- Prove2me | solution 1 for Komlos.support_tent_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:42:48.081959+00:00
-- url     : https://prove2.me/submissions/3104b03b-e4c0-4c86-b3b0-b64b0d7f538c

module
public import Mathlib
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
public import Theorems.hex_55.hex_33.Thm_Komlos_tent_eq_zero

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset
namespace Komlos
theorem _root_.solution (M : ℕ) : Function.support (tent M) ⊆ Icc (-(M : ℤ)) M := by
  intro j hj
  by_contra h
  exact hj (tent_eq_zero (by grind))
end Komlos
