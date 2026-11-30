-- Prove2me | solution 1 for Dipath.covered_partwise.covered_partwise_first_part_d
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:33:09.424537+00:00
-- url     : https://prove2.me/submissions/c60dac70-a937-4a7b-b9ff-00c40cec4a53

import Definitions.hex_ca.hex_19.Def_Lean4_cover_lemma
import Definitions.hex_17.hex_a7.Def_Lean4_dipath_subtype
import Definitions.hex_f9.hex_dd.Def_Lean4_SplitPath_split_properties
import Definitions.hex_20.hex_65.Def_Lean4_path_cover
import Theorems.hex_48.hex_a5.Thm_Dipath_covered_partwise_covered_partwise_of_covered_by_intervals
import Theorems.hex_98.hex_0d.Thm_Dipath_covered_partwise_covered_by_intervals_of_covered_partwise
import Theorems.hex_1f.hex_64.Thm_SplitProperties_firstPart_range_interval_partial_coe


set_option autoImplicit true
open Set
open scoped unitInterval
noncomputable section
open Dipath
variable {X : dTopCat} {X₀ X₁ : Set X}
open covered
open Dipath.covered_partwise
namespace Dipath.covered_partwise
theorem _root_.solution (hX : X₀ ∪ X₁ = Set.univ) {n d : ℕ} (hd_n : d.succ < n.succ) :
    ∀ {x₀ x₁ : X} {γ : Dipath x₀ x₁} (_ : covered_partwise hX γ n),
      covered_partwise hX (SplitDipath.FirstPart γ $ Fraction (Nat.succ_pos n) (le_of_lt hd_n)) d := by
  intro x y γ hγ
  apply covered_partwise_of_covered_by_intervals
  intro i hi
  rw [SplitProperties.firstPart_range_interval_partial_coe γ hd_n hi]
  exact covered_by_intervals_of_covered_partwise n hγ i (lt_trans hi hd_n)
end Dipath.covered_partwise
