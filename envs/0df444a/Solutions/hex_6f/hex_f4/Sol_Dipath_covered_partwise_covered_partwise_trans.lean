-- Prove2me | solution 1 for Dipath.covered_partwise.covered_partwise_trans
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:35:57.97133+00:00
-- url     : https://prove2.me/submissions/c09c9cd3-a2b6-417d-9ec3-7e832b450fa6

import Definitions.hex_ca.hex_19.Def_Lean4_cover_lemma
import Definitions.hex_17.hex_a7.Def_Lean4_dipath_subtype
import Definitions.hex_f9.hex_dd.Def_Lean4_SplitPath_split_properties
import Definitions.hex_20.hex_65.Def_Lean4_path_cover
import Theorems.hex_48.hex_a5.Thm_Dipath_covered_partwise_covered_partwise_of_covered_by_intervals
import Theorems.hex_98.hex_0d.Thm_Dipath_covered_partwise_covered_by_intervals_of_covered_partwise
import Theorems.hex_ca.hex_c3.Thm_Dipath_cast_image
import Theorems.hex_0a.hex_f6.Thm_DirectedMap_ext
import Theorems.hex_16.hex_4d.Thm_Fraction_Fraction_coe
import Theorems.hex_29.hex_e6.Thm_Fraction_ofPos_coe
import Theorems.hex_f8.hex_3b.Thm_P2M_SplitProperties_AuxEqualities_h__d78dd5b921d0
import Theorems.hex_75.hex_6b.Thm_SplitProperties_firstPart_eq_of_split_point_eq
import Theorems.hex_1f.hex_64.Thm_SplitProperties_firstPart_range_interval_partial_coe
import Theorems.hex_e0.hex_51.Thm_SplitProperties_first_part_trans
import Theorems.hex_99.hex_61.Thm_SplitProperties_secondPart_eq_of_split_point_eq
import Theorems.hex_49.hex_7f.Thm_SplitProperties_secondPart_range_partial_interval_coe
import Theorems.hex_53.hex_92.Thm_SplitProperties_second_part_trans
attribute [local simp] Fraction.Fraction_coe
attribute [local simp] Fraction.ofPos_coe



set_option autoImplicit true
open Set
open scoped unitInterval
noncomputable section
open Dipath
variable {X : dTopCat} {X₀ X₁ : Set X}
open covered
open Dipath.covered_partwise
namespace Dipath.covered_partwise
theorem _root_.solution  {hX : X₀ ∪ X₁ = Set.univ} {n : ℕ} {x₀ x₁ x₂ : X} {γ₁ : Dipath x₀ x₁}
  {γ₂ : Dipath x₁ x₂} (hγ₁ : covered_partwise hX γ₁ n) (hγ₂ : covered_partwise hX γ₂ n) :
    covered_partwise hX (γ₁.trans γ₂) (n + n).succ := by
  apply covered_partwise_of_covered_by_intervals
  intros i hi
  have h_lt : n.succ < (n + n).succ.succ := by linarith
  have h₁ : Fraction (Nat.succ_pos (n + n).succ) (le_of_lt h_lt) = Fraction.ofPos two_pos := by
    apply Subtype.ext
    rw [Fraction.Fraction_coe, Fraction.ofPos_coe]
    push_cast
    field_simp
    <;> ring

  by_cases h : i < n.succ
  · rw [←SplitProperties.firstPart_range_interval_partial_coe (γ₁.trans γ₂) h_lt h]
    rw [SplitProperties.firstPart_eq_of_split_point_eq (γ₁.trans γ₂) h₁]
    rw [SplitProperties.first_part_trans γ₁ γ₂]
    rw [Dipath.cast_image, Dipath.cast_image]
    exact covered_by_intervals_of_covered_partwise n hγ₁ i h
  · set k := i - n.succ with k_def
    push_neg at h
    rw [show i = k + n.succ by rw [k_def, Nat.sub_add_cancel]; exact h]
    have hn : (n + n).succ - n = n.succ := by rw [Nat.succ_sub, Nat.add_sub_cancel]; exact Nat.le_add_right n n
    have hn' : (↑(n + n).succ : ℝ) - ↑n = ↑n + 1 := by
      rw [←Nat.cast_succ n, ←hn, Nat.cast_sub]
      exact le_of_lt (Nat.lt_of_succ_lt_succ h_lt)
    have : i < n.succ + n.succ := by linarith
    have hk : k < n.succ := k_def ▸ (tsub_lt_iff_left h).mpr this
    have hk' : k < (n + n).succ - n := hn.symm ▸ hk
    rw [←SplitProperties.secondPart_range_partial_interval_coe (γ₁.trans γ₂) h_lt hk']
    rw [SplitProperties.secondPart_eq_of_split_point_eq (γ₁.trans γ₂) h₁]
    rw [SplitProperties.second_part_trans γ₁ γ₂]
    rw [Dipath.cast_image, Dipath.cast_image, hn']
    exact covered_by_intervals_of_covered_partwise n hγ₂ k hk
end Dipath.covered_partwise
