-- Prove2me | solution 1 for N4Code.lm_caseB_col7_reduce
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:32:54.890046+00:00
-- url     : https://prove2.me/submissions/2e2823bf-b57e-4087-a443-8354b252877b

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_7a.hex_34.Thm_N4Code_exists_col_of_colVal
import Theorems.hex_83.hex_a6.Thm_N4Code_rowPermutedCode_equiv
import Theorems.hex_21.hex_b4.Thm_N4Code_flipHighColumns_equiv
import Theorems.hex_75.hex_ed.Thm_N4Code_lm_types_3567
import Theorems.hex_8c.hex_25.Thm_N4Code_colOfNat_colVal
import Theorems.hex_d2.hex_0b.Thm_N4Code_count_pos_of_colVal
import Theorems.hex_38.hex_f7.Thm_N4Code_equivalent_trans


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution (C : Code n)
    (hcols : ∀ t : Fin n, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 7)
    (h7 : 0 < count C 7) (h1 : count C 1 = 0) (h2 : count C 2 = 0) (h4 : count C 4 = 0) :
    ∃ Ct : Code n, Equivalent C Ct ∧ 0 < count Ct 1 ∧
      (∀ t : Fin n, colVal (Ct t) = 1 ∨ colVal (Ct t) = 3 ∨ colVal (Ct t) = 5 ∨ colVal (Ct t) = 6) := by
  let Ct : Code n := flipHighColumns (rowPermutedCode rho03 C)
  have hEq : Equivalent C Ct :=
    equivalent_trans (rowPermutedCode_equiv rho03 C) (flipHighColumns_equiv (rowPermutedCode rho03 C))
  refine ⟨Ct, hEq, ?_, ?_⟩
  · have h7pos : 1 ≤ count C 7 := by omega
    rcases exists_col_of_colVal C 7 h7pos with ⟨t, ht⟩
    have hc : C t = colOfNat 7 := by rw [← colOfNat_colVal (C t), ht]
    have hct : Ct t = col1 := by
      change (if decide (7 < colVal (rowPermute rho03 (C t))) then
          flipCol (rowPermute rho03 (C t)) else rowPermute rho03 (C t)) = col1
      rw [hc]
      decide
    exact count_pos_of_colVal Ct t (by rw [hct]; decide)
  · intro t
    rcases lm_types_3567 C hcols h1 h2 h4 t with hv3 | hv5 | hv6 | hv7
    · have hc : C t = colOfNat 3 := by rw [← colOfNat_colVal (C t), hv3]
      change colVal (if decide (7 < colVal (rowPermute rho03 (C t))) then
          flipCol (rowPermute rho03 (C t)) else rowPermute rho03 (C t)) = 1 ∨
        colVal (if decide (7 < colVal (rowPermute rho03 (C t))) then
          flipCol (rowPermute rho03 (C t)) else rowPermute rho03 (C t)) = 3 ∨
        colVal (if decide (7 < colVal (rowPermute rho03 (C t))) then
          flipCol (rowPermute rho03 (C t)) else rowPermute rho03 (C t)) = 5 ∨
        colVal (if decide (7 < colVal (rowPermute rho03 (C t))) then
          flipCol (rowPermute rho03 (C t)) else rowPermute rho03 (C t)) = 6
      rw [hc]
      decide
    · have hc : C t = colOfNat 5 := by rw [← colOfNat_colVal (C t), hv5]
      change colVal (if decide (7 < colVal (rowPermute rho03 (C t))) then
          flipCol (rowPermute rho03 (C t)) else rowPermute rho03 (C t)) = 1 ∨
        colVal (if decide (7 < colVal (rowPermute rho03 (C t))) then
          flipCol (rowPermute rho03 (C t)) else rowPermute rho03 (C t)) = 3 ∨
        colVal (if decide (7 < colVal (rowPermute rho03 (C t))) then
          flipCol (rowPermute rho03 (C t)) else rowPermute rho03 (C t)) = 5 ∨
        colVal (if decide (7 < colVal (rowPermute rho03 (C t))) then
          flipCol (rowPermute rho03 (C t)) else rowPermute rho03 (C t)) = 6
      rw [hc]
      decide
    · have hc : C t = colOfNat 6 := by rw [← colOfNat_colVal (C t), hv6]
      change colVal (if decide (7 < colVal (rowPermute rho03 (C t))) then
          flipCol (rowPermute rho03 (C t)) else rowPermute rho03 (C t)) = 1 ∨
        colVal (if decide (7 < colVal (rowPermute rho03 (C t))) then
          flipCol (rowPermute rho03 (C t)) else rowPermute rho03 (C t)) = 3 ∨
        colVal (if decide (7 < colVal (rowPermute rho03 (C t))) then
          flipCol (rowPermute rho03 (C t)) else rowPermute rho03 (C t)) = 5 ∨
        colVal (if decide (7 < colVal (rowPermute rho03 (C t))) then
          flipCol (rowPermute rho03 (C t)) else rowPermute rho03 (C t)) = 6
      rw [hc]
      decide
    · have hc : C t = colOfNat 7 := by rw [← colOfNat_colVal (C t), hv7]
      change colVal (if decide (7 < colVal (rowPermute rho03 (C t))) then
          flipCol (rowPermute rho03 (C t)) else rowPermute rho03 (C t)) = 1 ∨
        colVal (if decide (7 < colVal (rowPermute rho03 (C t))) then
          flipCol (rowPermute rho03 (C t)) else rowPermute rho03 (C t)) = 3 ∨
        colVal (if decide (7 < colVal (rowPermute rho03 (C t))) then
          flipCol (rowPermute rho03 (C t)) else rowPermute rho03 (C t)) = 5 ∨
        colVal (if decide (7 < colVal (rowPermute rho03 (C t))) then
          flipCol (rowPermute rho03 (C t)) else rowPermute rho03 (C t)) = 6
      rw [hc]
      decide
end N4Code
