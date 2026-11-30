-- Prove2me | solution 1 for N4Code.Columns07_of_types_13567
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:22:47.266393+00:00
-- url     : https://prove2.me/submissions/529a96b2-34d0-4b54-ba9a-af12b807b7c7

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_4d.hex_ed.Thm_N4Code_colVal_mem_of_totalCounts
import Theorems.hex_15.hex_cf.Thm_N4Code_colBit_eq_testBit


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n)
    (h : totalCounts C {1, 3, 5, 6, 7} = n) : Columns07 C := by
  intro t
  have hm := colVal_mem_of_totalCounts C ({1, 3, 5, 6, 7} : Finset ℕ) h t
  simp [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h1 | h3 | h5 | h6 | h7
  · change colBit ⟨0, by decide⟩ (C t) = false
    rw [colBit_eq_testBit, h1]
    decide
  · change colBit ⟨0, by decide⟩ (C t) = false
    rw [colBit_eq_testBit, h3]
    decide
  · change colBit ⟨0, by decide⟩ (C t) = false
    rw [colBit_eq_testBit, h5]
    decide
  · change colBit ⟨0, by decide⟩ (C t) = false
    rw [colBit_eq_testBit, h6]
    decide
  · change colBit ⟨0, by decide⟩ (C t) = false
    rw [colBit_eq_testBit, h7]
    decide
end N4Code
