-- Prove2me | solution 1 for Combinatorics.Line.exists_of_density_atTop
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:14:21.46979+00:00
-- url     : https://prove2.me/submissions/694213ea-bd12-46f4-a0e9-c1f75a9d4669

module
public import Definitions.hex_f2.hex_65.Def_DensityHalesJewett_Szemeredi
public import Definitions.hex_ad.hex_bc.Def_DensityHalesJewett_Solution
public import Theorems.hex_24.hex_2e.Thm_Combinatorics_Line_exists_of_density


set_option autoImplicit true
@[expose] public section
public section
open Filter Finset
open Combinatorics
open Combinatorics Combinatorics.Line
namespace Combinatorics.Line
theorem _root_.solution (α : Type*) [Fintype α] [Nontrivial α] (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ A : Finset (Fin n → α), δ * (Fintype.card α : ℝ) ^ n ≤ #A →
      ∃ l : Line α (Fin n), ∀ x : α, l x ∈ A := by
  refine eventually_atTop.2 ⟨densityTheoremBound (Fintype.card α) δ, ?_⟩
  intro n hn A hAδ
  exact exists_of_density α δ hδ n hn A hAδ
end Combinatorics.Line
