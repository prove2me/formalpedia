-- Prove2me | solution 1 for Dipath.covered.covered_refl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:35:23.806143+00:00
-- url     : https://prove2.me/submissions/7fcdfe7e-5096-43ca-b74e-0178d2fab8eb

import Definitions.hex_ca.hex_19.Def_Lean4_cover_lemma
import Definitions.hex_17.hex_a7.Def_Lean4_dipath_subtype
import Definitions.hex_f9.hex_dd.Def_Lean4_SplitPath_split_properties
import Definitions.hex_20.hex_65.Def_Lean4_path_cover

set_option autoImplicit true
open Set
open scoped unitInterval
noncomputable section
open Dipath
variable {X : dTopCat} {X₀ X₁ : Set X}
open Dipath.covered
variable {x₀ x₁ : X}
namespace Dipath.covered
theorem _root_.solution (x : X) (hX : X₀ ∪ X₁ = univ) : covered hX (Dipath.refl x) := by
  cases ((Set.mem_union x X₀ X₁).mp (Filter.mem_top.mpr hX x))
  case inl hx₀ => left; exact DiSubtype.range_refl_subset_of_mem hx₀
  case inr hx₁ => right; exact DiSubtype.range_refl_subset_of_mem hx₁
end Dipath.covered
