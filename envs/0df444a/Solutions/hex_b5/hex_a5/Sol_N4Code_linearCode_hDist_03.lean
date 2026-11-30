-- Prove2me | solution 1 for N4Code.linearCode_hDist_03
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:05:11.303829+00:00
-- url     : https://prove2.me/submissions/09bcda93-d597-4af7-b33e-2701c2ba5a4d

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_5d.hex_38.Thm_N4Code_hammingDist_rows_of_types
import Theorems.hex_fd.hex_f0.Thm_N4Code_linear_col_type
import Theorems.hex_43.hex_c4.Thm_N4Code_linear_count_3
import Theorems.hex_88.hex_c2.Thm_N4Code_linear_count_5


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (a b c : ℕ) :
    hammingDist (row (linearCode a b c) ⟨0, by decide⟩) (row (linearCode a b c) ⟨3, by decide⟩) = a + b := by
  have hS : ∀ t : Fin (a + b + c), colVal (linearCode a b c t) ∈ ({3, 5, 6} : Finset ℕ) := by
    intro t
    rcases linear_col_type (n3 := a) (n5 := b) (n6 := c) t with h3 | h5 | h6
    · simp [h3]
    · simp [h5]
    · simp [h6]
  rw [hammingDist_rows_of_types (linearCode a b c) ⟨0, by decide⟩ ⟨3, by decide⟩ ({3, 5, 6} : Finset ℕ) hS]
  have h3a : (3 : ℕ).testBit 3 = false := by decide
  have h3b : (3 : ℕ).testBit 0 = true := by decide
  have h5a : (5 : ℕ).testBit 3 = false := by decide
  have h5b : (5 : ℕ).testBit 0 = true := by decide
  have h6a : (6 : ℕ).testBit 3 = false := by decide
  have h6b : (6 : ℕ).testBit 0 = false := by decide
  simp [Finset.sum_insert, h3a, h5a, h6a,
    linear_count_3, linear_count_5]
end N4Code
