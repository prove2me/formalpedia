-- Prove2me | solution 1 for N4Code.lm_case1_wC_even
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:33:03.80895+00:00
-- url     : https://prove2.me/submissions/34df4bb1-f0d0-43ed-943b-22da94aa4847

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_b5.hex_c1.Thm_N4Code_exists_col1_of_count_pos
import Theorems.hex_2e.hex_b9.Thm_N4Code_Y3_empty_iff
import Theorems.hex_3a.hex_53.Thm_N4Code_one_bit_flip
import Theorems.hex_e5.hex_40.Thm_N4Code_one_bit_flip_strict
import Theorems.hex_9c.hex_84.Thm_N4Code_Columns07_of_types_1356
import Theorems.hex_9e.hex_df.Thm_N4Code_class2_of_w24_even_odd_w03_w13
import Theorems.hex_bf.hex_25.Thm_N4Code_class3_of_cond2
import Theorems.hex_ee.hex_be.Thm_N4Code_class3_of_cond3
import Theorems.hex_6f.hex_ce.Thm_N4Code_equivalent_refl


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution (C : Code n)
    (htot : totalCounts C {1,3,5,6} = n) (h1pos : 0 < count C 1)
    (hwC : Even (hammingDist (row2 C) (row3 C)))
    (hnoStrict : ∀ D : Code n, UniversalStrictBetter D C → False) :
    ∃ C' : Code n, Equivalent C C' ∧ (ClassI C' ∨ ClassII C' ∨ ClassIII C') := by
  have h07 : Columns07 C := Columns07_of_types_1356 C htot
  rcases exists_col1_of_count_pos C (by omega : 1 ≤ count C 1) with ⟨t, ht1⟩
  let C' : Code n := replaceColumn C t col3
  have hcol' : C' t = col3 := by simp [C', replaceColumn]
  have hsame : ∀ u : Fin n, u ≠ t → C' u = C u := by
    intro u hu
    simp [C', replaceColumn, hu]
  have hflip := one_bit_flip C C' t ht1 hcol' hsame hwC h07
  have hbetter : UniversalBetter C' C := hflip.1
  have heqiff : UniversalEqual C' C ↔
      (Odd (hammingDist (row0 C) (row2 C)) ∧ Odd (hammingDist (row1 C) (row2 C))) ∨
      (count C 1 = 1 ∧ count C 2 = 0 ∧ count C 4 = 0 ∧ count C 5 = 0 ∧
          count C 7 = 0 ∧ Odd (count C 3) ∧ Odd (count C 6)) ∨
      (count C 1 = 1 ∧ count C 2 = 0 ∧ count C 4 = 0 ∧ count C 6 = 0 ∧
          count C 7 = 0 ∧ Odd (count C 3) ∧ Odd (count C 5)) := hflip.2
  by_cases hcond : (Odd (hammingDist (row0 C) (row2 C)) ∧ Odd (hammingDist (row1 C) (row2 C))) ∨
      (count C 1 = 1 ∧ count C 2 = 0 ∧ count C 4 = 0 ∧ count C 5 = 0 ∧
          count C 7 = 0 ∧ Odd (count C 3) ∧ Odd (count C 6)) ∨
      (count C 1 = 1 ∧ count C 2 = 0 ∧ count C 4 = 0 ∧ count C 6 = 0 ∧
          count C 7 = 0 ∧ Odd (count C 3) ∧ Odd (count C 5))
  · rcases hcond with hi | hii | hiii
    · rcases hi with ⟨hw03, hw13⟩
      exact ⟨C, equivalent_refl C,
        Or.inr (Or.inl (class2_of_w24_even_odd_w03_w13 C htot h1pos hw03 hw13 hwC))⟩
    · rcases hii with ⟨h1, _h2, _h4, h5z, _h7, h3o, h6o⟩
      exact ⟨C, equivalent_refl C,
        Or.inr (Or.inr (class3_of_cond2 C htot h1 h5z h3o h6o))⟩
    · rcases hiii with ⟨h1, _h2, _h4, h6z, _h7, h3o, h5o⟩
      rcases class3_of_cond3 C h07 htot h1 h6z h3o h5o with ⟨C'', hEq, hC3⟩
      exact ⟨C'', hEq, Or.inr (Or.inr hC3)⟩
  · have hnotempty : ¬ ∀ y : Word n, ¬ Y3 C t y := by
      intro hy
      exact hcond ((Y3_empty_iff C t ht1 hwC h07).mp hy)
    have hY3 : ∃ y : Word n, Y3 C t y := by
      by_contra hnone
      apply hnotempty
      intro y hy
      exact hnone ⟨y, hy⟩
    have hstrict : UniversalStrictBetter C' C :=
      one_bit_flip_strict C C' t ht1 hcol' hsame hwC hY3
    exfalso
    exact hnoStrict C' hstrict
end N4Code
