-- Prove2me | solution 1 for Erdos274.ExpWeight.add_mem_shift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:13:54.624993+00:00
-- url     : https://prove2.me/submissions/1dedb073-3b4c-4741-b9ae-e3d0490f422e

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
omit [Fintype ι]
namespace Erdos274.ExpWeight
theorem _root_.solution {e : ι → ℕ} {S : Set (ι → ℕ)} {y : ι → ℕ} (hy : y ∈ S) :
    y + e ∈ shift e S :=
  ⟨y, hy, rfl⟩
end Erdos274.ExpWeight
