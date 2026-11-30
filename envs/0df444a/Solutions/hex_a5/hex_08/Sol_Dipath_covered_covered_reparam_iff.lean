-- Prove2me | solution 1 for Dipath.covered.covered_reparam_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:33:04.989899+00:00
-- url     : https://prove2.me/submissions/f5c0b847-c446-4788-86de-4288593a90cb

import Definitions.hex_ca.hex_19.Def_Lean4_cover_lemma
import Definitions.hex_17.hex_a7.Def_Lean4_dipath_subtype
import Definitions.hex_f9.hex_dd.Def_Lean4_SplitPath_split_properties
import Definitions.hex_20.hex_65.Def_Lean4_path_cover
import Theorems.hex_3e.hex_0f.Thm_Dipath_range_reparam


set_option autoImplicit true
open Set
open scoped unitInterval
noncomputable section
open Dipath
variable {X : dTopCat} {X₀ X₁ : Set X}
open Dipath.covered
variable {x₀ x₁ : X}
namespace Dipath.covered
theorem _root_.solution (γ : Dipath x₀ x₁) (hX : X₀ ∪ X₁ = univ) (f : D(I, I)) (hf₀ : f 0 = 0) (hf₁ : f 1 = 1) :
    covered hX γ ↔ covered hX (γ.reparam f hf₀ hf₁) := by
  unfold covered
  rw [Dipath.range_reparam _ _]
end Dipath.covered
