-- Prove2me | solution 1 for N4Code.row0_eq_row1_of_no_five_six
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:24:37.541699+00:00
-- url     : https://prove2.me/submissions/40e0775e-7b89-4741-aac5-594006430a0f

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_61.hex_a2.Thm_N4Code_colVal_eq_one_iff_col1
import Theorems.hex_12.hex_75.Thm_N4Code_colVal_eq_three_iff_col3
import Theorems.hex_d2.hex_0b.Thm_N4Code_count_pos_of_colVal


set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (h5 : count C 5 = 0) (h6 : count C 6 = 0) :
    row0 C = row1 C := by
  funext u
  rcases htypes u with h1' | h3' | h5' | h6'
  · have hc : C u = col1 := (colVal_eq_one_iff_col1 (C u)).1 h1'
    simp [hc, col1, row0, row1, row, colBit]
  · have hc : C u = col3 := (colVal_eq_three_iff_col3 (C u)).1 h3'
    simp [hc, col3, row0, row1, row, colBit]
  · have hpos : 1 ≤ count C 5 := count_pos_of_colVal C u h5'
    omega
  · have hpos : 1 ≤ count C 6 := count_pos_of_colVal C u h6'
    omega
end N4Code
