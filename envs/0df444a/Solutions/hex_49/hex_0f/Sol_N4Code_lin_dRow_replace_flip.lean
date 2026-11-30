-- Prove2me | solution 1 for N4Code.lin_dRow_replace_flip
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:35:51.730028+00:00
-- url     : https://prove2.me/submissions/934ebbd9-efc9-494e-8327-796b594078df

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_2b.hex_06.Thm_N4Code_dRow_eq_indicator_sum


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (y : Word n)
    (hcol : C t = col3) (j : Fin 4) (hj : j = 1 ∨ j = 2) :
    dRow (replaceColumn C t col5) j y = dRow C j (flipBit t y) := by
  rcases hj with rfl | rfl
  · rw [dRow_eq_indicator_sum, dRow_eq_indicator_sum]
    apply Finset.sum_congr rfl
    intro u _
    by_cases h : u = t <;> by_cases hy : y t = true <;>
      simp [replaceColumn, flipBit, colBit, col3, col5, h, hcol, hy]
  · rw [dRow_eq_indicator_sum, dRow_eq_indicator_sum]
    apply Finset.sum_congr rfl
    intro u _
    by_cases h : u = t <;> by_cases hy : y t = true <;>
      simp [replaceColumn, flipBit, colBit, col3, col5, h, hcol, hy]
end N4Code
