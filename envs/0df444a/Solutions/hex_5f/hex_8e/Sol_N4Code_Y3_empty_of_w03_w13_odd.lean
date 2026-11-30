-- Prove2me | solution 1 for N4Code.Y3_empty_of_w03_w13_odd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:25:49.465802+00:00
-- url     : https://prove2.me/submissions/e366ca15-2c42-49b2-9193-1fa156f36ed7

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_55.hex_01.Thm_N4Code_Y3_implies_dRow2_eq_dRow0_or_dRow1
import Theorems.hex_d5.hex_70.Thm_N4Code_dRow_ij_sum_parity_odd

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (hcol : C t = col1)
    (hw0 : Odd (hammingDist (row0 C) (row2 C)))
    (hw1 : Odd (hammingDist (row1 C) (row2 C))) :
    ∀ y : Word n, ¬ Y3 C t y := by
  intro y hy
  rcases Y3_implies_dRow2_eq_dRow0_or_dRow1 C t y hcol hy with hd0 | hd1
  · have hodd : Odd (dRow C 0 y + dRow C 2 y) :=
      (dRow_ij_sum_parity_odd C ⟨0, by decide⟩ ⟨2, by decide⟩ y).mpr hw0
    rw [hd0] at hodd
    rcases hodd with ⟨l, hl⟩
    omega
  · have hodd : Odd (dRow C 1 y + dRow C 2 y) :=
      (dRow_ij_sum_parity_odd C ⟨1, by decide⟩ ⟨2, by decide⟩ y).mpr hw1
    rw [hd1] at hodd
    rcases hodd with ⟨l, hl⟩
    omega
end N4Code
