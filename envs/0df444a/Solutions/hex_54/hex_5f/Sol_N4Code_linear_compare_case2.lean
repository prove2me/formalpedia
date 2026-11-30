-- Prove2me | solution 1 for N4Code.linear_compare_case2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:40:29.8187+00:00
-- url     : https://prove2.me/submissions/d65f9504-2d35-4e68-b5da-dc47e58bf468

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_03.hex_53.Thm_N4Code_lin_cumulative_no_y5
import Theorems.hex_6b.hex_48.Thm_N4Code_linY3_empty_n3_1
import Theorems.hex_0c.hex_d6.Thm_N4Code_linY3_nonempty_case2
import Theorems.hex_06.hex_cc.Thm_N4Code_linY5_empty_of_same_parity_3_6
import Theorems.hex_3d.hex_2e.Thm_N4Code_lin_strict_no_y5

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (hn3 : n3 > 0) (h : SameParity n3 n5 n6) :
    (n3 = 1 → UniversalEqual (replaceColumn (linearCode n3 n5 n6) ⟨0, by omega⟩ col5)
      (linearCode n3 n5 n6)) ∧
    (n3 ≥ 2 → UniversalStrictBetter (replaceColumn (linearCode n3 n5 n6) ⟨0, by omega⟩ col5)
      (linearCode n3 n5 n6)) := by
  have hcol : (linearCode n3 n5 n6) ⟨0, by omega⟩ = col3 := by
    simp [linearCode]
    omega
  have h36 : Even n3 ↔ Even n6 := h.1.trans h.2
  have h5empty : ∀ y : Word (n3 + n5 + n6),
      ¬ linY5 (linearCode n3 n5 n6) ⟨0, by omega⟩ y :=
    fun y => linY5_empty_of_same_parity_3_6 (n3 := n3) (n5 := n5) h36 y
      ⟨0, by omega⟩ hcol
  have hcom := lin_cumulative_no_y5 (C := linearCode n3 n5 n6)
    (C' := replaceColumn (linearCode n3 n5 n6) ⟨0, by omega⟩ col5)
    ⟨0, by omega⟩ hcol rfl
    (by intro u hu; simp [replaceColumn, hu]) h5empty
  constructor
  · intro hn31
    apply hcom.2.mpr
    intro y hy
    exact linY3_empty_n3_1 hn31 y ⟨0, by omega⟩ hcol hy
  · intro hn3ge
    have hne : ∃ y : Word (n3 + n5 + n6), linY3 (linearCode n3 n5 n6) ⟨0, by omega⟩ y :=
      linY3_nonempty_case2 hn3ge h
    exact lin_strict_no_y5 (C := linearCode n3 n5 n6)
      (C' := replaceColumn (linearCode n3 n5 n6) ⟨0, by omega⟩ col5)
      ⟨0, by omega⟩ hcol rfl
      (by intro u hu; simp [replaceColumn, hu]) h5empty hne
end N4Code
