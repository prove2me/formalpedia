-- Prove2me | solution 1 for Erdos274.ExpWeight.w_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:07:28.470458+00:00
-- url     : https://prove2.me/submissions/0ec6dcf1-c38e-45c4-9430-38630f7cd3f1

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
theorem _root_.solution (r : ι → ℝ≥0∞) (a b : ι → ℕ) : w r (a + b) = w r a * w r b := by
  simp only [w, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
end Erdos274.ExpWeight
