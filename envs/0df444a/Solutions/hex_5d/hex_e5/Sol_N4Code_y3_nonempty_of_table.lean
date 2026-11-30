-- Prove2me | solution 1 for N4Code.y3_nonempty_of_table
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:26:00.047975+00:00
-- url     : https://prove2.me/submissions/19ea38ec-f025-46f6-a5c9-419ea417b6ab

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_85.hex_2a.Thm_N4Code_Y3_of_weights_1
import Theorems.hex_38.hex_30.Thm_N4Code_exists_goodWord_one
import Theorems.hex_9f.hex_03.Thm_N4Code_tableY3_bounds

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n)
    (hcol : C t = col1) (h07 : Columns07 C)
    (a1 a2 a3 a4 a5 a6 a7 : ℕ)
    (ha1 : 1 ≤ a1)
    (hb1 : a1 ≤ count C 1) (hb2 : a2 ≤ count C 2) (hb3 : a3 ≤ count C 3)
    (hb4 : a4 ≤ count C 4) (hb5 : a5 ≤ count C 5) (hb6 : a6 ≤ count C 6)
    (hb7 : a7 ≤ count C 7)
    (hEq : 2 * (a2 + a3 + a6 + a7) = count C 2 + count C 3 + count C 6 + count C 7)
    (hLe2 : 2 * (a4 + a5 + a6 + a7) ≤ count C 4 + count C 5 + count C 6 + count C 7)
    (hLe4 : 2 * (a1 + a3 + a5 + a7) ≤ count C 1 + count C 3 + count C 5 + count C 7) :
    ∃ y : Word n, Y3 C t y := by
  let k : ℕ → ℕ := tableY3 a1 a2 a3 a4 a5 a6 a7
  have hk1 : 1 ≤ k 1 := by simp [k, tableY3, ha1]
  have hkfeas : ∀ i ∈ Finset.Icc 0 15, k i ≤ count C i := by
    apply tableY3_bounds C a1 a2 a3 a4 a5 a6 a7 hb1 hb2 hb3 hb4 hb5 hb6 hb7
  have ht : colVal (C t) = 1 := by rw [hcol]; decide
  rcases exists_goodWord_one C k t ht hk1 hkfeas with ⟨y, hy1, hw⟩
  have hw1 : w_i C 1 y = a1 := by
    have := hw 1 (by simp)
    simpa [k, tableY3] using this
  have hw2 : w_i C 2 y = a2 := by
    have := hw 2 (by simp)
    simpa [k, tableY3] using this
  have hw3 : w_i C 3 y = a3 := by
    have := hw 3 (by simp)
    simpa [k, tableY3] using this
  have hw4 : w_i C 4 y = a4 := by
    have := hw 4 (by simp)
    simpa [k, tableY3] using this
  have hw5 : w_i C 5 y = a5 := by
    have := hw 5 (by simp)
    simpa [k, tableY3] using this
  have hw6 : w_i C 6 y = a6 := by
    have := hw 6 (by simp)
    simpa [k, tableY3] using this
  have hw7 : w_i C 7 y = a7 := by
    have := hw 7 (by simp)
    simpa [k, tableY3] using this
  refine ⟨y, ?_⟩
  apply Y3_of_weights_1 C t y hcol h07 hy1
  · rw [hw2, hw3, hw6, hw7]
    omega
  · rw [hw4, hw5, hw6, hw7]
    omega
  · rw [hw1, hw3, hw5, hw7]
    omega
end N4Code
