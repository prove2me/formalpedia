-- Prove2me | solution 1 for Komlos.card_Icc_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:07:05.707392+00:00
-- url     : https://prove2.me/submissions/8dab4549-d314-4ba0-a65e-5626845ebcce

module
public import Mathlib
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
public import Theorems.hex_86.hex_12.Thm_Komlos_tent_neg
public import Theorems.hex_20.hex_e1.Thm_Komlos_tent_zero
attribute [local simp] Komlos.tent_neg
attribute [local simp] Komlos.tent_zero

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset
namespace Komlos
theorem _root_.solution (M : ℕ) : #(Icc (-(M : ℤ)) M) = 2 * M + 1 := by
  simp only [Int.card_Icc]
  omega
end Komlos
