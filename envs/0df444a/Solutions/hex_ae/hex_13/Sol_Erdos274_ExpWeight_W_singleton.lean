-- Prove2me | solution 1 for Erdos274.ExpWeight.W_singleton
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:05:01.897332+00:00
-- url     : https://prove2.me/submissions/5f4fa089-6ec5-449f-b6a0-4699055e4202

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Indicator
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Theorems.hex_9f.hex_13.Thm_Erdos274_ExpWeight_W_empty
attribute [local simp] Erdos274.ExpWeight.W_empty

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.ExpWeight
open scoped ENNReal
open Set
variable {ι : Type*} [Fintype ι]
variable {r : ι → ℝ≥0∞}
namespace Erdos274.ExpWeight
theorem _root_.solution (z : ι → ℕ) : W r {z} = w r z := by
  rw [W, tsum_eq_single z fun y hy ↦ indicator_of_notMem (by simpa using hy) _]
  exact indicator_of_mem rfl _
end Erdos274.ExpWeight
