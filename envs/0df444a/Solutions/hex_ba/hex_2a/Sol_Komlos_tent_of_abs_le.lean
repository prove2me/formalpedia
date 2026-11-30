-- Prove2me | solution 1 for Komlos.tent_of_abs_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:41:46.580053+00:00
-- url     : https://prove2.me/submissions/a6bd9a59-bbb9-4e65-8cb0-019b2c0b43a9

module
public import Mathlib
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset
namespace Komlos
theorem _root_.solution {M : ℕ} {j : ℤ} (h : |j| ≤ (M : ℤ)) : tent M j = (M : ℝ) - |(j : ℝ)| := by
  rw [tent, max_eq_left_iff, sub_nonneg, ← Int.cast_abs]
  exact_mod_cast h
end Komlos
