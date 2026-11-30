-- Prove2me | solution 1 for Erdos274.ApexCharging.apexJ_of_part
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:25:29.1874+00:00
-- url     : https://prove2.me/submissions/12aa9d60-8b4d-4f08-b942-ea9607f377bd

module
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Order.UpperLower.Closure
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Theorems.hex_f1.hex_d9.Thm_Erdos274_ApexCharging_add_mem_shift_up
public import Theorems.hex_a6.hex_fe.Thm_Erdos274_ApexCharging_apexJ_mem_defect
public import Theorems.hex_d8.hex_2e.Thm_Erdos274_ApexCharging_eq_of_up_antichain_add_eq

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.ApexCharging
open Set ExpWeight
open scoped ENNReal
variable {ι : Type*}
variable [DecidableEq ι] {i j : ι} {t : ℕ}
namespace Erdos274.ApexCharging
theorem _root_.solution {H₀ : Set (ι → ℕ)} (hH₀ : IsAntichain (· ≤ ·) H₀)
    (hij : i ≠ j) (ht : 1 ≤ t) {h hd l : ι → ℕ} (hh : h ∈ H₀) (hhd : hd ∈ up H₀)
    (hl : Pi.single j 1 ≤ l ∨ Pi.single i t ≤ l) (hpt : hd + l = h + Pi.single j 1) :
    (hd = h ∧ l = Pi.single j 1) ∨
      h + Pi.single j 1 ∈ defect (up H₀) (Pi.single i t) (Pi.single j 1) := by
  rcases hl with hl | hl
  · left
    exact eq_of_up_antichain_add_eq hH₀ hh hhd hl hpt
  · right
    exact apexJ_mem_defect hH₀ hij ht hh (hpt ▸ add_mem_shift_up hhd hl)
end Erdos274.ApexCharging
