-- Prove2me | solution 1 for Erdos274.SevenClosure.sum_le_W_of_mapsTo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:05:18.114067+00:00
-- url     : https://prove2.me/submissions/26fbf79f-5381-4508-8ce3-3019ecff4da0

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Indicator
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Theorems.hex_92.hex_36.Thm_Erdos274_ExpWeight_sum_le_W_of_mapsTo

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenClosure
open Set ExpWeight
open scoped ENNReal
variable {ι κ : Type*} [Fintype ι] {r : ι → ℝ≥0∞}
namespace Erdos274.SevenClosure
theorem _root_.solution (J : Finset κ) (g : κ → ι → ℕ)
    (hinj : Set.InjOn g J) {S : Set (ι → ℕ)} (hS : ∀ p ∈ J, g p ∈ S) :
    ∑ p ∈ J, w r (g p) ≤ W r S := ExpWeight.sum_le_W_of_mapsTo J g hinj hS
end Erdos274.SevenClosure
