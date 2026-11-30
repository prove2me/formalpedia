-- Prove2me | solution 1 for Komlos.sum_tent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:30:13.287495+00:00
-- url     : https://prove2.me/submissions/baeea40a-e810-4c46-bb42-7b4f17e31431

module
public import Mathlib
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
public import Theorems.hex_86.hex_12.Thm_Komlos_tent_neg
public import Theorems.hex_20.hex_e1.Thm_Komlos_tent_zero
public import Theorems.hex_a7.hex_77.Thm_Komlos_card_Icc_neg
public import Theorems.hex_e1.hex_e2.Thm_Komlos_sum_Icc_comp_tent_add_one
attribute [local simp] Komlos.tent_neg
attribute [local simp] Komlos.tent_zero

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset
namespace Komlos
theorem _root_.solution (M : ℕ) : ∑ j ∈ Icc (-(M : ℤ)) M, tent M j = (M : ℝ) ^ 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    push_cast
    apply (sum_Icc_comp_tent_add_one M id rfl).trans
    simp only [id, sum_add_distrib, ih, sum_const, card_Icc_neg, nsmul_eq_mul]
    grind
end Komlos
