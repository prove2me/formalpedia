-- Prove2me | solution 1 for Komlos.abs_tent_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:15:49.718316+00:00
-- url     : https://prove2.me/submissions/41f7ea00-f009-432e-8116-db2bcaf4e51e

module
public import Mathlib
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset
namespace Komlos
theorem _root_.solution (M : ℕ) (j k : ℤ) : |tent M j - tent M k| ≤ |(j : ℝ) - (k : ℝ)| := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  grind
end Komlos
