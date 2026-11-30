-- Prove2me | solution 1 for N4Code.Y3_implies_dRow2_eq_dRow0_or_dRow1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:25:06.426597+00:00
-- url     : https://prove2.me/submissions/00a6f41d-934b-4329-bddb-220d3583021c

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_13.hex_0b.Thm_N4Code_dPp_eq_col1
import Theorems.hex_78.hex_ec.Thm_N4Code_dOp_eq_min_col1
import Theorems.hex_d3.hex_77.Thm_N4Code_Y3_implies_htrue

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (y : Word n)
    (hcol : C t = col1) (hy : Y3 C t y) :
    dRow C 2 y = dRow C 0 y ∨ dRow C 2 y = dRow C 1 y := by
  rcases hy with ⟨hpp_eq, hlt, hdP_eq⟩
  have hyt : y t = true := Y3_implies_htrue C t y hcol ⟨hpp_eq, hlt, hdP_eq⟩
  have hdPp : dPp C t y = dP C y - 1 := (dPp_eq_col1 C t y hcol).1 hyt
  have hdOp_min : dOp C t y =
      min (dRow C 0 y - 1) (min (dRow C 1 y - 1) (dRow C 3 y + 1)) :=
    dOp_eq_min_col1 C t y hcol hyt
  have hpp_eq' : dP C y - 1 = min (dRow C 0 y - 1) (min (dRow C 1 y - 1) (dRow C 3 y + 1)) := by
    rw [← hdPp, ← hdOp_min]
    exact hpp_eq
  have hd2 : dRow C 2 y = min (dRow C 0 y) (min (dRow C 1 y) (dRow C 3 y)) := by
    unfold dP dO at hdP_eq
    simpa [dRow, row0, row1, row2, row3] using hdP_eq
  by_cases h03 : dRow C 0 y ≤ min (dRow C 1 y) (dRow C 3 y)
  · left
    rw [hd2, min_eq_left h03]
  · right
    have h30 : min (dRow C 1 y) (dRow C 3 y) < dRow C 0 y := lt_of_not_ge h03
    by_cases h13 : dRow C 1 y ≤ dRow C 3 y
    · rw [hd2, min_eq_right (le_of_lt h30), min_eq_left h13]
    · have h31 : dRow C 3 y < dRow C 1 y := lt_of_not_ge h13
      exfalso
      have hd3 : dRow C 2 y = dRow C 3 y := by
        rw [hd2, min_eq_right (le_of_lt h30), min_eq_right (le_of_lt h31)]
      have hdP3 : dP C y = dRow C 3 y := by
        change dRow C 2 y = dRow C 3 y
        exact hd3
      rw [hdP3] at hpp_eq'
      have hlt' : dRow C 3 y - 1 < dRow C 3 y := by
        rw [hdPp] at hlt
        rw [hdP3] at hlt
        exact hlt
      have hmin_ge : dRow C 3 y ≤ min (dRow C 0 y - 1) (min (dRow C 1 y - 1) (dRow C 3 y + 1)) := by
        apply le_min
        · omega
        · apply le_min <;> omega
      omega
end N4Code
