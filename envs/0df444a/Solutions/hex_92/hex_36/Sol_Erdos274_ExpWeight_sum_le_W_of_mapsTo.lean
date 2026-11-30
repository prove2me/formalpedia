-- Prove2me | solution 1 for Erdos274.ExpWeight.sum_le_W_of_mapsTo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:57:49.456803+00:00
-- url     : https://prove2.me/submissions/a1586e3c-1147-418b-ad07-6aa35a09926e

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Indicator
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Theorems.hex_9b.hex_16.Thm_Erdos274_ExpWeight_W_mono
public import Theorems.hex_8b.hex_ed.Thm_Erdos274_ExpWeight_W_finset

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
theorem _root_.solution (J : Finset κ) (g : κ → ι → ℕ)
    (hinj : Set.InjOn g J) {S : Set (ι → ℕ)} (hS : ∀ p ∈ J, g p ∈ S) :
    ∑ p ∈ J, w r (g p) ≤ W r S := by
  classical
  rw [← Finset.sum_image hinj, ← W_finset]
  refine W_mono fun z hz ↦ ?_
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
  exact hS p hp
end Erdos274.ExpWeight
