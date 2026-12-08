-- Prove2me | solution 2 for Dipath.covered_partwise.covered_partwise_cast_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:59:28.830556+00:00
-- url     : https://prove2.me/submissions/30586215-098e-4c59-ac60-556b283b97f1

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
open covered
open Dipath.covered_partwise
theorem solution  (hX : X₀ ∪ X₁ = univ) {n : ℕ} :
    ∀ {x₀ x₁ x₀' x₁' : X} (γ : Dipath x₀ x₁) (hx₀ : x₀' = x₀) (hx₁ : x₁' = x₁),
    covered_partwise hX γ n ↔ covered_partwise hX (γ.cast hx₀ hx₁) n := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold covered_partwise; try unfold cast; first | tauto | simp_all | grind | aesop)
