-- Prove2me | solution 1 for Dipath.covered.covered_of_covered_trans
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:33:01.816865+00:00
-- url     : https://prove2.me/submissions/eb5b9bba-4075-42b6-b66c-713bc249aa38

import Definitions.hex_ca.hex_19.Def_Lean4_cover_lemma
import Definitions.hex_17.hex_a7.Def_Lean4_dipath_subtype
import Definitions.hex_f9.hex_dd.Def_Lean4_SplitPath_split_properties
import Definitions.hex_20.hex_65.Def_Lean4_path_cover
import Theorems.hex_fc.hex_22.Thm_Dipath_trans_range


set_option autoImplicit true
open Set
open scoped unitInterval
noncomputable section
open Dipath
variable {X : dTopCat} {X₀ X₁ : Set X}
open Dipath.covered
variable {x₀ x₁ : X}
namespace Dipath.covered
theorem _root_.solution {x₂ : X} {γ₁: Dipath x₀ x₁} {γ₂ : Dipath x₁ x₂}
  {hX : X₀ ∪ X₁ = univ} (hγ : covered hX (γ₁.trans γ₂)):
    (covered hX γ₁ ∧ covered hX γ₂) := by
  unfold covered at *
  rw [Dipath.trans_range _ _] at hγ
  cases hγ
  case inl h =>
    constructor
    · exact Or.inl $ subset_trans subset_union_left h
    · exact Or.inl $ subset_trans subset_union_right h
  case inr h =>
    constructor
    · exact Or.inr $ subset_trans subset_union_left h
    · exact Or.inr $ subset_trans subset_union_right h
end Dipath.covered
