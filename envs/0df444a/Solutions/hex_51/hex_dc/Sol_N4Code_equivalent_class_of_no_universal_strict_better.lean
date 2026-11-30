-- Prove2me | solution 1 for N4Code.equivalent_class_of_no_universal_strict_better
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:48:02.422095+00:00
-- url     : https://prove2.me/submissions/5992d2eb-e1a3-4ce4-847b-c0a6c9381492

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_18.hex_15.Thm_N4Code_zero_column_not_optimal
import Theorems.hex_dc.hex_d9.Thm_N4Code_classIII_not_optimal
import Theorems.hex_f0.hex_5d.Thm_N4Code_colVal_eq_zero_iff_col0
import Theorems.hex_8e.hex_64.Thm_N4Code_colVal_flipCol
import Theorems.hex_21.hex_b4.Thm_N4Code_flipHighColumns_equiv
import Theorems.hex_c8.hex_8a.Thm_N4Code_lm_all
import Theorems.hex_fe.hex_18.Thm_N4Code_noStrict_of_equiv


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (n : ℕ) (hn : n > 3) (C : Code n)
    (hnoStrict : ∀ D : Code n, UniversalStrictBetter D C → False) :
    ∃ C' : Code n, Equivalent C C' ∧
      (IsLinear C' ∨ ClassI C' ∨ ClassII C') := by
  have hcols : ∀ t : Fin n, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 14 := by
    intro t
    constructor
    · by_contra hnot
      have hv0 : colVal (C t) = 0 := by
        have hle15 := colVal_le_15 (C t)
        omega
      exact zero_column_not_optimal hn hnoStrict t ((colVal_eq_zero_iff_col0 (C t)).mp hv0)
    · by_contra hnot
      have hv15 : colVal (C t) = 15 := by
        have hle15 := colVal_le_15 (C t)
        omega
      -- a type-15 column flips to type-0, and `flipHighColumns` is equivalent
      have hflip0 : colVal (flipCol (C t)) = 0 := by
        rw [colVal_flipCol, hv15]
      have hfc0 : flipCol (C t) = col0 := (colVal_eq_zero_iff_col0 (flipCol (C t))).mp hflip0
      have hc0 : flipHighColumns C t = col0 := by
        unfold flipHighColumns
        have hgt7 : 7 < colVal (C t) := by rw [hv15]; decide
        rw [if_pos (decide_eq_true hgt7)]
        exact hfc0
      have hEq1 : Equivalent C (flipHighColumns C) := flipHighColumns_equiv C
      have hnoStrict1 : ∀ D : Code n, UniversalStrictBetter D (flipHighColumns C) → False :=
        noStrict_of_equiv hnoStrict hEq1
      exact zero_column_not_optimal hn hnoStrict1 t hc0
  rcases lm_all n (by omega : 2 ≤ n) C hcols hnoStrict with ⟨C', hEq, hcl⟩
  rcases hcl with hlin | hci | hcii | hciii
  · exact ⟨C', hEq, Or.inl hlin⟩
  · exact ⟨C', hEq, Or.inr (Or.inl hci)⟩
  · exact ⟨C', hEq, Or.inr (Or.inr hcii)⟩
  · exfalso
    have hnoStrictC' : ∀ D : Code n, UniversalStrictBetter D C' → False :=
      noStrict_of_equiv hnoStrict hEq
    exact classIII_not_optimal hn hciii hnoStrictC'
end N4Code
