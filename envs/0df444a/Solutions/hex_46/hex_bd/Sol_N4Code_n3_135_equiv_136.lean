-- Prove2me | solution 1 for N4Code.n3_135_equiv_136
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:52:05.394398+00:00
-- url     : https://prove2.me/submissions/7f1e4def-406b-4a58-91a7-5fbf11f27583

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_bb.hex_c4.Thm_N4Code_colVal_unique_of_count_one
import Theorems.hex_5e.hex_9b.Thm_N4Code_equiv_types3
import Theorems.hex_4b.hex_45.Thm_N4Code_colVal_eq_five_iff_col5
import Theorems.hex_61.hex_a2.Thm_N4Code_colVal_eq_one_iff_col1
import Theorems.hex_12.hex_75.Thm_N4Code_colVal_eq_three_iff_col3
import Theorems.hex_d2.hex_0b.Thm_N4Code_count_pos_of_colVal
import Theorems.hex_7a.hex_34.Thm_N4Code_exists_col_of_colVal


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (C : Code 3)
    (h1 : count C 1 = 1) (h3 : count C 3 = 1) (h5 : count C 5 = 1) (h6 : count C 6 = 0)
    (hcols : ∀ t : Fin 3, colVal (C t) = 1 ∨ colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 6) :
    Equivalent C code136 := by
  have h1pos : 1 ≤ count C 1 := by rw [h1]
  have h3pos : 1 ≤ count C 3 := by rw [h3]
  have h5pos : 1 ≤ count C 5 := by rw [h5]
  rcases exists_col_of_colVal C 1 h1pos with ⟨t1, ht1⟩
  rcases exists_col_of_colVal C 3 h3pos with ⟨t3, ht3⟩
  rcases exists_col_of_colVal C 5 h5pos with ⟨t5, ht5⟩
  have huniq1 : ∀ u : Fin 3, colVal (C u) = 1 → u = t1 := colVal_unique_of_count_one (C := C) t1 ht1 h1
  have huniq3 : ∀ u : Fin 3, colVal (C u) = 3 → u = t3 := colVal_unique_of_count_one (C := C) t3 ht3 h3
  have huniq5 : ∀ u : Fin 3, colVal (C u) = 5 → u = t5 := colVal_unique_of_count_one (C := C) t5 ht5 h5
  have htypes : ∀ t : Fin 3, colVal (C t) = 1 ∨ colVal (C t) = 3 ∨ colVal (C t) = 5 := by
    intro t
    rcases hcols t with hv1 | hv3 | hv5 | hv6
    · left; exact hv1
    · right; left; exact hv3
    · right; right; exact hv5
    · exfalso; have hp : 1 ≤ count C 6 := count_pos_of_colVal C t hv6; omega
  have htne13 : t1 ≠ t3 := by
    intro heq
    have hv : colVal (C t1) = 3 := by rw [heq]; exact ht3
    norm_num [ht1] at hv
  have htne15 : t1 ≠ t5 := by
    intro heq
    have hv : colVal (C t1) = 5 := by rw [heq]; exact ht5
    norm_num [ht1] at hv
  have htne35 : t3 ≠ t5 := by
    intro heq
    have hv : colVal (C t3) = 5 := by rw [heq]; exact ht5
    norm_num [ht3] at hv
  let f135 : Fin 3 → Bool := fun t => t = t5
  have hc1 : C t1 = col1 := (colVal_eq_one_iff_col1 (C t1)).mp ht1
  have hc3 : C t3 = col3 := (colVal_eq_three_iff_col3 (C t3)).mp ht3
  have hc5 : C t5 = col5 := (colVal_eq_five_iff_col5 (C t5)).mp ht5
  have hD0 : code136 0 = rowPermute rho01 (if f135 t1 then flipCol (C t1) else C t1) := by
    simp [code136, f135, htne15, hc1]
    decide
  have hD1 : code136 1 = rowPermute rho01 (if f135 t3 then flipCol (C t3) else C t3) := by
    simp [code136, f135, htne35]
    rw [hc3]
    decide
  have hD2 : code136 2 = rowPermute rho01 (if f135 t5 then flipCol (C t5) else C t5) := by
    simp [code136, f135]
    rw [hc5]
    decide
  exact equiv_types3 C code136 1 3 5 rho01 f135 t1 t3 t5 ht1 ht3 ht5 huniq1 huniq3 huniq5 htypes htne13 htne15 htne35 hD0 hD1 hD2
end N4Code
