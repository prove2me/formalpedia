-- Prove2me | solution 1 for Erdos274.ExpWeight.W_union_add_inter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:57:39.192863+00:00
-- url     : https://prove2.me/submissions/e3958bd2-19ed-4a11-aa0e-0ec466fa9911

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
theorem _root_.solution (S T : Set (ι → ℕ)) :
    W r (S ∪ T) + W r (S ∩ T) = W r S + W r T := by
  simp only [W, ← ENNReal.tsum_add]
  exact tsum_congr fun z ↦ indicator_union_add_inter_apply (w r) S T z
end Erdos274.ExpWeight
