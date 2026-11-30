-- Prove2me | solution 1 for N4Code.n3_caseC_24_reduce
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:11:29.697002+00:00
-- url     : https://prove2.me/submissions/aea019b0-2933-42b4-9116-ff1ef2906572

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_8c.hex_25.Thm_N4Code_colOfNat_colVal
import Theorems.hex_6e.hex_c3.Thm_N4Code_count_fix7_rowPermute
import Theorems.hex_d2.hex_0b.Thm_N4Code_count_pos_of_colVal
import Theorems.hex_7a.hex_34.Thm_N4Code_exists_col_of_colVal
import Theorems.hex_da.hex_16.Thm_N4Code_rowPermute_fix0_cols17
import Theorems.hex_83.hex_a6.Thm_N4Code_rowPermutedCode_equiv


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (C : Code 3)
    (hcols : ∀ t : Fin 3, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 7)
    (h7z : count C 7 = 0)
    (h2 : 0 < count C 2) (h4 : 0 < count C 4) :
    ∃ Ct : Code 3, Equivalent C Ct ∧ 0 < count Ct 1 ∧ 0 < count Ct 2 ∧ count Ct 7 = 0 ∧
      (∀ t : Fin 3, 1 ≤ colVal (Ct t) ∧ colVal (Ct t) ≤ 7) := by
  let Ct : Code 3 := rowPermutedCode rho13 C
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
    · have h2pos : 1 ≤ count C 2 := by omega
      rcases exists_col_of_colVal C 2 h2pos with ⟨t, ht⟩
      have hc : C t = colOfNat 2 := by rw [← colOfNat_colVal (C t), ht]
      have hct : Ct t = colOfNat 2 := by
        change rowPermute rho13 (C t) = colOfNat 2
        rw [hc]
        decide
      exact count_pos_of_colVal Ct t (by rw [hct]; decide)
    · constructor
      · rw [count_fix7_rowPermute rho13 (by decide) C, h7z]
      · intro t
        change 1 ≤ colVal (rowPermute rho13 (C t)) ∧ colVal (rowPermute rho13 (C t)) ≤ 7
        exact rowPermute_fix0_cols17 C rho13 (by decide) hcols t
end N4Code
