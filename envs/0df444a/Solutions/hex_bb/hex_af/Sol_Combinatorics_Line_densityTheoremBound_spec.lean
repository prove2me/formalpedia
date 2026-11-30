-- Prove2me | solution 1 for Combinatorics.Line.densityTheoremBound_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:12:52.45423+00:00
-- url     : https://prove2.me/submissions/4a9a4dfb-9274-4a55-8463-d4b2a5c9110a

module
public import Definitions.hex_6a.hex_37.Def_DensityHalesJewett_DensityIncrement
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic.LinearCombination
public import Definitions.hex_ae.hex_0b.Def_DensityHalesJewett_Main
public import Theorems.hex_78.hex_a8.Thm_DensityHalesJewett_prefixCoordinateSubspace_apply
public import Theorems.hex_62.hex_84.Thm_Combinatorics_Line_exists_of_density_card_le_one
public import Theorems.hex_ec.hex_2f.Thm_Combinatorics_Line_exists_of_density_card_ge_two
public import Theorems.hex_c5.hex_0e.Thm_DensityHalesJewett_Subspace_mapLine_apply
public import Theorems.hex_f7.hex_d1.Thm_DensityHalesJewett_mem_fiber
attribute [local simp] DensityHalesJewett.Subspace.mapLine_apply
attribute [local simp] DensityHalesJewett.mem_fiber


attribute [local simp] DensityHalesJewett.prefixCoordinateSubspace_apply

set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open Combinatorics Combinatorics.Line
namespace Combinatorics.Line
theorem _root_.solution (α : Type*) [Fintype α] (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (hn : densityTheoremBound (Fintype.card α) δ ≤ n)
    (A : Finset (Fin n → α)) (hAδ : δ * (Fintype.card α : ℝ) ^ n ≤ #A) :
    ∃ l : Line α (Fin n), ∀ x : α, l x ∈ A := by
  by_cases hα : 2 ≤ Fintype.card α
  · refine exists_of_density_card_ge_two α hα δ hδ n ?_ A hAδ
    simpa only [densityTheoremBound, if_pos hα] using hn
  · refine exists_of_density_card_le_one α (by grind) δ hδ n ?_ A hAδ
    simpa only [densityTheoremBound, if_neg hα] using hn
end Combinatorics.Line
