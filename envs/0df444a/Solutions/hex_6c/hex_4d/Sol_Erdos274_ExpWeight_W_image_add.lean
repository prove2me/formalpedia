-- Prove2me | solution 1 for Erdos274.ExpWeight.W_image_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:05:12.578958+00:00
-- url     : https://prove2.me/submissions/8c79257c-a9ad-42b5-b010-db3f01ad4d4f

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Indicator
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Theorems.hex_a8.hex_23.Thm_Erdos274_ExpWeight_w_add
public import Theorems.hex_8b.hex_ed.Thm_Erdos274_ExpWeight_W_finset

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.ExpWeight
open scoped ENNReal
open Set
variable {ι : Type*} [Fintype ι]
variable {r : ι → ℝ≥0∞}
variable {ι κ : Type*} [Fintype ι] {r : ι → ℝ≥0∞}
namespace Erdos274.ExpWeight
theorem _root_.solution (s : Finset (ι → ℕ)) (e : ι → ℕ) :
    W r ((s.image (· + e) : Finset (ι → ℕ)) : Set (ι → ℕ)) =
      w r e * ∑ h ∈ s, w r h := by
  rw [W_finset, Finset.sum_image (fun x _ y _ hxy ↦ add_right_cancel hxy), Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ ↦ by rw [w_add, mul_comm]
end Erdos274.ExpWeight
