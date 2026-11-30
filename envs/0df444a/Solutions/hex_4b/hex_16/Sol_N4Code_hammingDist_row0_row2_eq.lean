-- Prove2me | solution 1 for N4Code.hammingDist_row0_row2_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:09:50.712877+00:00
-- url     : https://prove2.me/submissions/891d0901-55c6-47eb-891e-b9cb19e97bb2

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_a8.hex_78.Thm_N4Code_Columns07_le7
import Theorems.hex_5d.hex_38.Thm_N4Code_hammingDist_rows_of_types
import Theorems.hex_da.hex_ce.Thm_N4Code_sum_Icc0_7


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h07 : Columns07 C) :
    hammingDist (row0 C) (row2 C) = count C 2 + count C 3 + count C 6 + count C 7 := by
  have hS : ∀ t : Fin n, colVal (C t) ∈ Finset.Icc 0 7 := by
    intro t
    rw [Finset.mem_Icc]
    exact ⟨Nat.zero_le _, Columns07_le7 C h07 t⟩
  unfold row0 row2
  rw [hammingDist_rows_of_types C ⟨0, by decide⟩ ⟨2, by decide⟩ (Finset.Icc 0 7) hS, sum_Icc0_7]
  have h20 : (2 : ℕ).testBit 3 = false := by decide
  have h21 : (2 : ℕ).testBit 1 = true := by decide
  have h30 : (3 : ℕ).testBit 3 = false := by decide
  have h31 : (3 : ℕ).testBit 1 = true := by decide
  have h60 : (6 : ℕ).testBit 3 = false := by decide
  have h61 : (6 : ℕ).testBit 1 = true := by decide
  have h70 : (7 : ℕ).testBit 3 = false := by decide
  have h71 : (7 : ℕ).testBit 1 = true := by decide
  have h00 : (0 : ℕ).testBit 3 = false := by decide
  have h01 : (0 : ℕ).testBit 1 = false := by decide
  have h10 : (1 : ℕ).testBit 3 = false := by decide
  have h11 : (1 : ℕ).testBit 1 = false := by decide
  have h40 : (4 : ℕ).testBit 3 = false := by decide
  have h41 : (4 : ℕ).testBit 1 = false := by decide
  have h50 : (5 : ℕ).testBit 3 = false := by decide
  have h51 : (5 : ℕ).testBit 1 = false := by decide
  simp [h00, h01, h10, h11, h20, h21, h30, h31, h40, h41, h50, h51, h60, h61, h70, h71]
end N4Code
