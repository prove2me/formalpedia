-- Prove2me | solution 1 for N4Code.Y3_of_dRow2_eq_dRow1_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:47:02.962059+00:00
-- url     : https://prove2.me/submissions/074c8ae3-69aa-496c-8885-ca6044c7b573

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_4a.hex_a0.Thm_N4Code_dRow_ge_one_of_mismatch
import Theorems.hex_13.hex_0b.Thm_N4Code_dPp_eq_col1
import Theorems.hex_78.hex_ec.Thm_N4Code_dOp_eq_min_col1

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (y : Word n)
    (hcol : C t = col1) (hyt : y t = true)
    (h21eq : dRow C 2 y = dRow C 1 y)
    (h20 : dRow C 2 y ≤ dRow C 0 y)
    (h23 : dRow C 2 y ≤ dRow C 3 y) :
    Y3 C t y := by
  unfold Y3
  have hdP : dP C y = dRow C 2 y := rfl
  have hdO : dO C y = dRow C 2 y := by
    unfold dO
    rw [show hammingDist (row0 C) y = dRow C 0 y by rfl,
      show hammingDist (row1 C) y = dRow C 1 y by rfl,
      show hammingDist (row3 C) y = dRow C 3 y by rfl]
    rw [← h21eq]
    rw [min_eq_left h23]
    exact min_eq_right h20
  have hdPp : dPp C t y = dRow C 2 y - 1 := by
    simpa [dP, dRow, row2] using (dPp_eq_col1 C t y hcol).1 hyt
  have hdOp : dOp C t y = dRow C 2 y - 1 := by
    rw [dOp_eq_min_col1 C t y hcol hyt]
    rw [← h21eq]
    have h23' : dRow C 2 y - 1 ≤ dRow C 3 y + 1 := by omega
    rw [min_eq_left h23']
    exact min_eq_right (Nat.sub_le_sub_right h20 1)
  have hle1 : 1 ≤ dRow C 2 y := by
    have hne : y t ≠ row C ⟨2, by decide⟩ t := by
      simp [row, hcol, colBit, col1, hyt]
    exact dRow_ge_one_of_mismatch C ⟨2, by decide⟩ t y hne
  constructor
  · rw [hdPp, hdOp]
  constructor
  · rw [hdPp, hdP]
    omega
  · rw [hdP, hdO]
end N4Code
