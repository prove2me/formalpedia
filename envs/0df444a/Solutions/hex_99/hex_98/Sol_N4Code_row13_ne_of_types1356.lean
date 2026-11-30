-- Prove2me | solution 1 for N4Code.row13_ne_of_types1356
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:06:31.178424+00:00
-- url     : https://prove2.me/submissions/f764f504-d1f5-4ee2-a8f8-bcb8a3136ae8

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
    row1 C ≠ row3 C := by
  rcases exists_col1_of_count_pos C h1 with ⟨t, ht⟩
  intro h
  have htu : row1 C t = row3 C t := congrFun h t
  have hb1 : row1 C t = false := by
    change colBit ⟨1, by decide⟩ (C t) = false
    rw [colBit_eq_testBit, ht]
    decide
  have hb3 : row3 C t = true := by
    change colBit ⟨3, by decide⟩ (C t) = true
    rw [colBit_eq_testBit, ht]
    decide
  rw [hb1, hb3] at htu
  exact Bool.noConfusion htu
end N4Code
