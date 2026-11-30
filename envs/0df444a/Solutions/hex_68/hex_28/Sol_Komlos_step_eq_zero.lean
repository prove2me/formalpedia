-- Prove2me | solution 1 for Komlos.step_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:17:08.93386+00:00
-- url     : https://prove2.me/submissions/71ed48fd-c6db-4b8d-b737-a4774d598423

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
theorem _root_.solution {M : ℕ} {j : ℤ} (h : j ∉ Icc (1 - (M : ℤ)) M) : step M j = 0 := by
  rw [mem_Icc] at h
  rw [step, tent_eq_zero (by grind), tent_eq_zero (by grind), sub_zero]
end Komlos
