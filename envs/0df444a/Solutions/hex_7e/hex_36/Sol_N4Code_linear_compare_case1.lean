-- Prove2me | solution 1 for N4Code.linear_compare_case1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:40:25.700801+00:00
-- url     : https://prove2.me/submissions/e3ce55a4-9be7-45bc-b065-ab5927ba9ed2

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_03.hex_53.Thm_N4Code_lin_cumulative_no_y5
import Theorems.hex_af.hex_c9.Thm_N4Code_linY3_empty_of_odd_5_6
import Theorems.hex_06.hex_cc.Thm_N4Code_linY5_empty_of_same_parity_3_6
import Theorems.hex_e7.hex_08.Thm_N4Code_same_parity_3_5p_6_implies

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (hn3 : n3 > 0)
    (h : SameParity n3 (n5 + 1) n6) :
    UniversalEqual (replaceColumn (linearCode n3 n5 n6) ⟨0, by omega⟩ col5)
      (linearCode n3 n5 n6) := by
  have hcol : (linearCode n3 n5 n6) ⟨0, by omega⟩ = col3 := by
    simp [linearCode]
    omega
  have hpar := same_parity_3_5p_6_implies h
  have h5empty : ∀ y : Word (n3 + n5 + n6),
      ¬ linY5 (linearCode n3 n5 n6) ⟨0, by omega⟩ y :=
    fun y => linY5_empty_of_same_parity_3_6 (n3 := n3) (n5 := n5) hpar.1 y
      ⟨0, by omega⟩ hcol
  have h3empty : ∀ y : Word (n3 + n5 + n6),
      ¬ linY3 (linearCode n3 n5 n6) ⟨0, by omega⟩ y :=
    fun y => linY3_empty_of_odd_5_6 (n3 := n3) (n5 := n5) hpar.2 y
      ⟨0, by omega⟩ hcol
  have hcom := lin_cumulative_no_y5 (C := linearCode n3 n5 n6)
    (C' := replaceColumn (linearCode n3 n5 n6) ⟨0, by omega⟩ col5)
    ⟨0, by omega⟩ hcol rfl
    (by intro u hu; simp [replaceColumn, hu]) h5empty
  exact hcom.2.mpr h3empty
end N4Code
