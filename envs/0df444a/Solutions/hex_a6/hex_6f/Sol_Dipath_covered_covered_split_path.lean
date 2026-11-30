-- Prove2me | solution 1 for Dipath.covered.covered_split_path
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:33:40.476421+00:00
-- url     : https://prove2.me/submissions/3d0b4821-36b3-45b4-a4f8-4d0007b938b8

import Definitions.hex_ca.hex_19.Def_Lean4_cover_lemma
import Definitions.hex_17.hex_a7.Def_Lean4_dipath_subtype
import Definitions.hex_f9.hex_dd.Def_Lean4_SplitPath_split_properties
import Definitions.hex_20.hex_65.Def_Lean4_path_cover
import Theorems.hex_90.hex_15.Thm_Dipath_covered_covered_of_covered_trans
import Theorems.hex_a5.hex_08.Thm_Dipath_covered_covered_reparam_iff
import Theorems.hex_84.hex_69.Thm_SplitDipath_first_trans_second_reparam_eq_self
import Theorems.hex_5e.hex_15.Thm_SplitPath_first_trans_second_reparam_eq_self


set_option autoImplicit true
open Set
open scoped unitInterval
noncomputable section
open Dipath
variable {X : dTopCat} {X₀ X₁ : Set X}
open Dipath.covered
variable {x₀ x₁ : X}
namespace Dipath.covered
theorem _root_.solution {γ : Dipath x₀ x₁} {hX : X₀ ∪ X₁ = Set.univ} {T : I} (hT₀ : 0 < T) (hT₁ : T < 1) (hγ : covered hX γ):
    covered hX (SplitDipath.FirstPart γ T) ∧ covered hX (SplitDipath.SecondPart γ T) := by
  apply covered_of_covered_trans
  apply (covered_reparam_iff _ hX (SplitDipath.trans_reparam_map hT₀ hT₁) _ _).mpr
  rw [SplitDipath.first_trans_second_reparam_eq_self γ hT₀ hT₁] at hγ
  exact hγ
end Dipath.covered
