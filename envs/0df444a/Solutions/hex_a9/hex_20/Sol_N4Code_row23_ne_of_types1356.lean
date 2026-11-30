-- Prove2me | solution 1 for N4Code.row23_ne_of_types1356
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:06:35.040892+00:00
-- url     : https://prove2.me/submissions/feddbc2c-8652-4d6f-84cc-738a0e3ce2f8

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_15.hex_cf.Thm_N4Code_colBit_eq_testBit
import Theorems.hex_b5.hex_c1.Thm_N4Code_exists_col1_of_count_pos


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n)
    (_htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6) (h1 : 1 ≤ count C 1) :
    row2 C ≠ row3 C := by
  rcases exists_col1_of_count_pos C h1 with ⟨t, ht⟩
  intro h
  have htu : row2 C t = row3 C t := congrFun h t
  have hb2 : row2 C t = false := by
    change colBit ⟨2, by decide⟩ (C t) = false
    rw [colBit_eq_testBit, ht]
    decide
  have hb3 : row3 C t = true := by
    change colBit ⟨3, by decide⟩ (C t) = true
    rw [colBit_eq_testBit, ht]
    decide
  rw [hb2, hb3] at htu
  exact Bool.noConfusion htu
end N4Code
