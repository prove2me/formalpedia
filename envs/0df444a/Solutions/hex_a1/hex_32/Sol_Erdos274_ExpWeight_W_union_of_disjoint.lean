-- Prove2me | solution 1 for Erdos274.ExpWeight.W_union_of_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:58:16.826286+00:00
-- url     : https://prove2.me/submissions/5b0e2d7d-6110-4fbf-be2e-c3857655c8ca

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Indicator
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Theorems.hex_6b.hex_32.Thm_Erdos274_ExpWeight_W_union_add_inter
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
theorem _root_.solution {S T : Set (ι → ℕ)} (h : Disjoint S T) :
    W r (S ∪ T) = W r S + W r T := by
  have := W_union_add_inter (r := r) S T
  rwa [h.inter_eq, W_empty, add_zero] at this
end Erdos274.ExpWeight
