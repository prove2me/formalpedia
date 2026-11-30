-- Prove2me | solution 1 for Erdos274.ExpWeight.W_pi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:25:54.547644+00:00
-- url     : https://prove2.me/submissions/e3d45260-ea12-4313-97bb-44e4aea01451

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Indicator
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Theorems.hex_9f.hex_13.Thm_Erdos274_ExpWeight_W_empty
public import Theorems.hex_df.hex_ad.Thm_Erdos274_ExpWeight_tsum_pi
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
theorem _root_.solution (C : ι → Set ℕ) :
    W r (univ.pi C) = ∏ i, ∑' m, (C i).indicator (r i ^ ·) m := by
  rw [W, ← tsum_pi]
  refine tsum_congr fun z ↦ ?_
  by_cases hz : z ∈ univ.pi C
  · rw [indicator_of_mem hz, w]
    exact Finset.prod_congr rfl fun i _ ↦ (indicator_of_mem (hz i (mem_univ i)) _).symm
  · rw [indicator_of_notMem hz]
    obtain ⟨i, hi⟩ : ∃ i, z i ∉ C i := by simpa [Set.mem_univ_pi] using hz
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
end Erdos274.ExpWeight
