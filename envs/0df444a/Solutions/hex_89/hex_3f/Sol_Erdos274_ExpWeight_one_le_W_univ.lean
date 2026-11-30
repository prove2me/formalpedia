-- Prove2me | solution 1 for Erdos274.ExpWeight.one_le_W_univ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:06:20.78187+00:00
-- url     : https://prove2.me/submissions/73126982-6cf8-4c3e-b63b-3b787d94d932

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Indicator
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Theorems.hex_9b.hex_16.Thm_Erdos274_ExpWeight_W_mono
public import Theorems.hex_9f.hex_13.Thm_Erdos274_ExpWeight_W_empty
public import Theorems.hex_ae.hex_13.Thm_Erdos274_ExpWeight_W_singleton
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
variable {ι κ : Type*} [Fintype ι] {r : ι → ℝ≥0∞}
namespace Erdos274.ExpWeight
theorem _root_.solution : 1 ≤ W r univ := by
  have hzero : w r 0 = 1 := by simp [w]
  rw [← hzero, ← W_singleton]
  exact W_mono (subset_univ _)
end Erdos274.ExpWeight
