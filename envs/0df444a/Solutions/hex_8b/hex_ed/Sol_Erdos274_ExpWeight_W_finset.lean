-- Prove2me | solution 1 for Erdos274.ExpWeight.W_finset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:30:29.079824+00:00
-- url     : https://prove2.me/submissions/e5ed5092-5f83-4af3-8f84-01c8e0c52834

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Indicator
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight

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
theorem _root_.solution (s : Finset (ι → ℕ)) : W r (s : Set (ι → ℕ)) = ∑ z ∈ s, w r z := by
  exact (sum_eq_tsum_indicator (w r) s).symm
end Erdos274.ExpWeight
