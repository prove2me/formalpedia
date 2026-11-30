-- Prove2me | solution 1 for Komlos.tent_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:31:13.320354+00:00
-- url     : https://prove2.me/submissions/5775def1-c038-4b20-9401-a16f2f40b977

module
public import Mathlib
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset
namespace Komlos
theorem _root_.solution (M : ℕ) (j : ℤ) : tent M (-j) = tent M j := by simp [tent]
end Komlos
