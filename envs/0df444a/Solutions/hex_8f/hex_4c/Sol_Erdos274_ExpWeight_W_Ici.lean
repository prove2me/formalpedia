-- Prove2me | solution 1 for Erdos274.ExpWeight.W_Ici
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:05:02.70575+00:00
-- url     : https://prove2.me/submissions/309977c5-4586-48d0-93ab-583e7af0887b

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Indicator
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Theorems.hex_0d.hex_13.Thm_Erdos274_ExpWeight_mem_shift
public import Theorems.hex_9f.hex_13.Thm_Erdos274_ExpWeight_W_empty
public import Theorems.hex_1b.hex_38.Thm_Erdos274_ExpWeight_W_shift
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
theorem _root_.solution (y : ι → ℕ) : W r (Ici y) = w r y * W r univ := by
  rw [← W_shift]
  congr 1
  ext z
  simp [mem_shift]
end Erdos274.ExpWeight
