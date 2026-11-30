-- Prove2me | solution 1 for Erdos274.ExpWeight.W_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:55:20.841406+00:00
-- url     : https://prove2.me/submissions/7b9bdef3-d9a1-48e4-bdae-1afc8f5c7308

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
theorem _root_.solution {S T : Set (ι → ℕ)} (h : S ⊆ T) : W r S ≤ W r T :=
  ENNReal.tsum_le_tsum fun z ↦ indicator_le_indicator_of_subset h (fun _ ↦ zero_le) z
end Erdos274.ExpWeight
