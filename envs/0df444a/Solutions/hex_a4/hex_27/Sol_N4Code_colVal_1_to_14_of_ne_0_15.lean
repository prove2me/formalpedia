-- Prove2me | solution 1 for N4Code.colVal_1_to_14_of_ne_0_15
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:10:52.621576+00:00
-- url     : https://prove2.me/submissions/d4b19a90-7235-4cfd-85c9-b7f804444c3c

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_f0.hex_5d.Thm_N4Code_colVal_eq_zero_iff_col0
import Theorems.hex_8e.hex_64.Thm_N4Code_colVal_flipCol
import Theorems.hex_6c.hex_49.Thm_N4Code_flipCol_col0


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {c : Column} (h0 : c ≠ col0) (h15 : c ≠ col15) :
    1 ≤ colVal c ∧ colVal c ≤ 14 := by
  have hle15 := colVal_le_15 c
  have hne0 : colVal c ≠ 0 := by
    intro hv
    exact h0 ((colVal_eq_zero_iff_col0 c).mp hv)
  have hne15 : colVal c ≠ 15 := by
    intro hv
    have hflip0 : colVal (flipCol c) = 0 := by
      rw [colVal_flipCol, hv]
    have hfc0 : flipCol c = col0 := (colVal_eq_zero_iff_col0 (flipCol c)).mp hflip0
    apply h15
    have hff : flipCol (flipCol c) = flipCol col0 := congrArg flipCol hfc0
    have hinv : flipCol (flipCol c) = c := by
      ext j
      simp [flipCol]
    rw [hinv] at hff
    exact hff.trans flipCol_col0
  omega
end N4Code
