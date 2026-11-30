-- Prove2me | solution 1 for Dipath.covered.covered_subparam_of_covered
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:35:29.084943+00:00
-- url     : https://prove2.me/submissions/6102ae59-971c-4968-ba8e-d074cd175543

import Definitions.hex_ca.hex_19.Def_Lean4_cover_lemma
import Definitions.hex_17.hex_a7.Def_Lean4_dipath_subtype
import Definitions.hex_f9.hex_dd.Def_Lean4_SplitPath_split_properties
import Definitions.hex_20.hex_65.Def_Lean4_path_cover
import Theorems.hex_6b.hex_b2.Thm_Dipath_subparam_range


set_option autoImplicit true
open Set
open scoped unitInterval
noncomputable section
open Dipath
variable {X : dTopCat} {X₀ X₁ : Set X}
open Dipath.covered
variable {x₀ x₁ : X}
namespace Dipath.covered
theorem _root_.solution {γ : Dipath x₀ x₁} {hX : X₀ ∪ X₁ = univ} (hγ : covered hX γ) (f : D(I, I)) :
    covered hX (γ.subparam f) := by
  cases hγ
  case inl hγ =>
    exact Or.inl (subset_trans (Dipath.subparam_range γ f) hγ)
  case inr hγ =>
    exact Or.inr (subset_trans (Dipath.subparam_range γ f) hγ)
end Dipath.covered
