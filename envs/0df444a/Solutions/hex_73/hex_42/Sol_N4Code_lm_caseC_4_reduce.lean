-- Prove2me | solution 1 for N4Code.lm_caseC_4_reduce
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:32:44.282795+00:00
-- url     : https://prove2.me/submissions/0b43dd1e-6c3b-4adf-8dfb-3584ff5ef5f0

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_7a.hex_34.Thm_N4Code_exists_col_of_colVal
import Theorems.hex_83.hex_a6.Thm_N4Code_rowPermutedCode_equiv
import Theorems.hex_da.hex_16.Thm_N4Code_rowPermute_fix0_cols17
import Theorems.hex_8c.hex_25.Thm_N4Code_colOfNat_colVal
import Theorems.hex_d2.hex_0b.Thm_N4Code_count_pos_of_colVal


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution (C : Code n)
    (hcols : ∀ t : Fin n, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 7)
    (h4 : 0 < count C 4) (h7 : 0 < count C 7) :
    ∃ Ct : Code n, Equivalent C Ct ∧ 0 < count Ct 1 ∧ 0 < count Ct 7 ∧
      (∀ t : Fin n, 1 ≤ colVal (Ct t) ∧ colVal (Ct t) ≤ 7) := by
  let Ct : Code n := rowPermutedCode rho13 C
  refine ⟨Ct, rowPermutedCode_equiv rho13 C, ?_, ?_⟩
  · have h4pos : 1 ≤ count C 4 := by omega
    rcases exists_col_of_colVal C 4 h4pos with ⟨t, ht⟩
    have hc : C t = colOfNat 4 := by rw [← colOfNat_colVal (C t), ht]
    have hct : Ct t = col1 := by
      change rowPermute rho13 (C t) = col1
      rw [hc]
      decide
    exact count_pos_of_colVal Ct t (by rw [hct]; decide)
  · constructor
    · have h7pos : 1 ≤ count C 7 := by omega
      rcases exists_col_of_colVal C 7 h7pos with ⟨t, ht⟩
      have hc : C t = colOfNat 7 := by rw [← colOfNat_colVal (C t), ht]
      have hct : Ct t = col7 := by
        change rowPermute rho13 (C t) = col7
        rw [hc]
        decide
      exact count_pos_of_colVal Ct t (by rw [hct]; decide)
    · intro t
      change 1 ≤ colVal (rowPermute rho13 (C t)) ∧ colVal (rowPermute rho13 (C t)) ≤ 7
      exact rowPermute_fix0_cols17 C rho13 (by decide) hcols t
end N4Code
