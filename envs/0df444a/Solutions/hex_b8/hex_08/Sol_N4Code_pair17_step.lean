-- Prove2me | solution 1 for N4Code.pair17_step
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T06:12:19.809644+00:00
-- url     : https://prove2.me/submissions/eb201d9a-c870-47e6-872c-048088d6fbb6

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_b5.hex_c1.Thm_N4Code_exists_col1_of_count_pos
import Theorems.hex_2f.hex_69.Thm_N4Code_exists_col7_of_count_pos
import Theorems.hex_60.hex_cf.Thm_N4Code_columns07_replace_of_le7
import Theorems.hex_15.hex_c8.Thm_N4Code_count_replace_dec
import Theorems.hex_65.hex_17.Thm_N4Code_count_replace_eq
import Theorems.hex_3b.hex_d3.Thm_N4Code_two_bit_flip


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h07 : Columns07 C) (h1 : 0 < count C 1) (h7 : 0 < count C 7) :
    ∃ C' : Code n, UniversalBetter C' C ∧ Columns07 C' ∧ count C' 0 = count C 0 ∧
      count C' 7 = count C 7 - 1 := by
  rcases exists_col1_of_count_pos C (by omega : 1 ≤ count C 1) with ⟨t₁, ht₁⟩
  rcases exists_col7_of_count_pos C (by omega : 1 ≤ count C 7) with ⟨t₂, ht₂⟩
  have htne : t₁ ≠ t₂ := by
    intro h
    have hv1 : colVal (C t₂) = 1 := by rw [← h, ht₁]; decide
    have hv7 : colVal (C t₂) = 7 := by rw [ht₂]; decide
    omega
  let C1 : Code n := replaceColumn C t₁ col3
  let C' : Code n := replaceColumn C1 t₂ col5
  have h3 : C' t₁ = col3 := by simp [C', C1, replaceColumn, htne]
  have h5 : C' t₂ = col5 := by simp [C', C1, replaceColumn]
  have hsame : ∀ u : Fin n, u ≠ t₁ → u ≠ t₂ → C' u = C u := by
    intro u hu1 hu2
    simp [C', C1, replaceColumn, hu1, hu2]
  have hbetter : UniversalBetter C' C := (two_bit_flip C C' t₁ t₂ htne ht₁ ht₂ h3 h5 hsame h07).1
  have h07' : Columns07 C' := by
    have h1' : Columns07 C1 := columns07_replace_of_le7 C h07 t₁ col3 (by decide)
    exact columns07_replace_of_le7 C1 h1' t₂ col5 (by decide)
  have h0' : count C' 0 = count C 0 := by
    have h0c1 : count C1 0 = count C 0 := count_replace_eq C t₁ col3 0 (by rw [ht₁]; decide) (by decide)
    have h0c' : count C' 0 = count C1 0 := count_replace_eq C1 t₂ col5 0 (by
      have hC1 : C1 t₂ = C t₂ := by simp [C1, replaceColumn, htne.symm]
      rw [hC1, ht₂]; decide) (by decide)
    rw [h0c', h0c1]
  have h7' : count C' 7 = count C 7 - 1 := by
    have h7c1 : count C1 7 = count C 7 := count_replace_eq C t₁ col3 7 (by rw [ht₁]; decide) (by decide)
    have h7c' : count C' 7 = count C1 7 - 1 := count_replace_dec C1 t₂ col5 7 (by
      have hC1 : C1 t₂ = C t₂ := by simp [C1, replaceColumn, htne.symm]
      rw [hC1, ht₂]; decide) (by decide)
    rw [h7c', h7c1]
  exact ⟨C', hbetter, h07', h0', h7'⟩
end N4Code
