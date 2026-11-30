-- Prove2me | solution 1 for Dipath.covered_partwise.covered_partwise_cast_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:35:35.35786+00:00
-- url     : https://prove2.me/submissions/d5a00139-a9f8-440f-8c21-ccf802d2ea93

import Definitions.hex_ca.hex_19.Def_Lean4_cover_lemma
import Definitions.hex_17.hex_a7.Def_Lean4_dipath_subtype
import Definitions.hex_f9.hex_dd.Def_Lean4_SplitPath_split_properties
import Definitions.hex_20.hex_65.Def_Lean4_path_cover
import Theorems.hex_1e.hex_df.Thm_Dipath_covered_covered_cast_iff
import Theorems.hex_8e.hex_71.Thm_SplitProperties_firstPart_cast
import Theorems.hex_21.hex_1f.Thm_SplitProperties_secondPart_cast


set_option autoImplicit true
open Set
open scoped unitInterval
noncomputable section
open Dipath
variable {X : dTopCat} {X₀ X₁ : Set X}
open covered
open Dipath.covered_partwise
namespace Dipath.covered_partwise
theorem _root_.solution  (hX : X₀ ∪ X₁ = univ) {n : ℕ} :
    ∀ {x₀ x₁ x₀' x₁' : X} (γ : Dipath x₀ x₁) (hx₀ : x₀' = x₀) (hx₁ : x₁' = x₁),
    covered_partwise hX γ n ↔ covered_partwise hX (γ.cast hx₀ hx₁) n := by
  induction n

  case zero =>
    intros x₀ x₁ x₀' x₁' γ hx₀ hx₁
    exact covered_cast_iff _ _ _ _

  case succ n ih =>
    intros x₀ x₁ x₀' x₁' γ hx₀ hx₁
    unfold covered_partwise
    rw [SplitProperties.firstPart_cast, SplitProperties.secondPart_cast]
    constructor
    · rintro ⟨hγ₁, hγ₂⟩
      constructor
      · exact (covered_cast_iff _ _ _ _).mp hγ₁
      · exact (ih _ _ _).mp hγ₂
    · rintro ⟨hγ₁, hγ₂⟩
      constructor
      · exact (covered_cast_iff _ _ _ _).mpr hγ₁
      · exact (ih _ _ _).mpr hγ₂
end Dipath.covered_partwise
