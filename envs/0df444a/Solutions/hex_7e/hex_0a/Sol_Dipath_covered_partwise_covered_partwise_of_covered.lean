-- Prove2me | solution 1 for Dipath.covered_partwise.covered_partwise_of_covered
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:34:16.520304+00:00
-- url     : https://prove2.me/submissions/7dc76a1d-85ca-48c5-9772-c23a102947c8

import Definitions.hex_ca.hex_19.Def_Lean4_cover_lemma
import Definitions.hex_17.hex_a7.Def_Lean4_dipath_subtype
import Definitions.hex_f9.hex_dd.Def_Lean4_SplitPath_split_properties
import Definitions.hex_20.hex_65.Def_Lean4_path_cover
import Theorems.hex_a6.hex_6f.Thm_Dipath_covered_covered_split_path
import Theorems.hex_54.hex_7d.Thm_Fraction_ofPos_lt_one
import Theorems.hex_fd.hex_49.Thm_Fraction_ofPos_pos


set_option autoImplicit true
open Set
open scoped unitInterval
noncomputable section
open Dipath
variable {X : dTopCat} {X₀ X₁ : Set X}
open covered
open Dipath.covered_partwise
namespace Dipath.covered_partwise
theorem _root_.solution {hX : X₀ ∪ X₁ = Set.univ} (n : ℕ) :
    ∀ {x₀ x₁ : X} {γ : Dipath x₀ x₁}, covered hX γ → covered_partwise hX γ n := by
  induction n

  case zero =>
    intros _ _ _ hγ
    exact hγ

  case succ n ih =>
    intros x₀ x₁ γ hγ
    constructor
    · exact (covered_split_path (Fraction.ofPos_pos _) (Fraction.ofPos_lt_one (by norm_num)) hγ).left
    · apply ih
      exact (covered_split_path (Fraction.ofPos_pos _) (Fraction.ofPos_lt_one (by norm_num)) hγ).right
end Dipath.covered_partwise
