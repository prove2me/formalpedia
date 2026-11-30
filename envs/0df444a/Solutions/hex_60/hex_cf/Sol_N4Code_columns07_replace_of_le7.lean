-- Prove2me | solution 1 for N4Code.columns07_replace_of_le7
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:13:35.991499+00:00
-- url     : https://prove2.me/submissions/4588a2f6-fcfb-4f79-95af-93a69c36175c

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_93.hex_98.Thm_N4Code_testBit3_eq_false_of_le7
import Theorems.hex_15.hex_cf.Thm_N4Code_colBit_eq_testBit


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h07 : Columns07 C) (t : Fin n)
    (s' : Column) (hs' : colVal s' ≤ 7) : Columns07 (replaceColumn C t s') := by
  intro u
  by_cases hu : u = t
  · subst u
    simp [replaceColumn]
    change colBit ⟨0, by decide⟩ s' = false
    rw [colBit_eq_testBit]
    exact testBit3_eq_false_of_le7 (colVal s') hs'
  · have h := h07 u
    simpa [replaceColumn, hu] using h
end N4Code
