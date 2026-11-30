-- Prove2me | solution 1 for Erdos274.ApexCharging.w_single
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:58:10.230446+00:00
-- url     : https://prove2.me/submissions/26aa7726-9f99-4a3d-b076-7bca46b47317

module
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Order.UpperLower.Closure
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Theorems.hex_9f.hex_13.Thm_Erdos274_ExpWeight_W_empty
attribute [local simp] Erdos274.ExpWeight.W_empty



set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.ApexCharging
open Set ExpWeight
open scoped ENNReal
variable {ι : Type*}
variable [DecidableEq ι] {i j : ι} {t : ℕ}
variable [Fintype ι]
namespace Erdos274.ApexCharging
theorem _root_.solution (r : ι → ℝ≥0∞) (i : ι) (m : ℕ) : w r (Pi.single i m) = r i ^ m := by
  rw [w, Finset.prod_eq_single i (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk])
    (by simp)]
  simp
end Erdos274.ApexCharging
