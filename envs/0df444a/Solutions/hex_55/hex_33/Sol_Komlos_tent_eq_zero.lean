-- Prove2me | solution 1 for Komlos.tent_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:37:28.780784+00:00
-- url     : https://prove2.me/submissions/46242d75-0973-4854-8b1b-2d37a23a767c

module
public import Mathlib
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset
namespace Komlos
theorem _root_.solution {M : ℕ} {j : ℤ} (h : (M : ℤ) ≤ |j|) : tent M j = 0 := by
  rw [tent, max_eq_right_iff, sub_nonpos, ← Int.cast_abs]
  exact_mod_cast h
end Komlos
