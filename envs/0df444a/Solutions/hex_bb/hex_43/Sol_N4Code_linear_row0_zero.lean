-- Prove2me | solution 1 for N4Code.linear_row0_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:33:43.723149+00:00
-- url     : https://prove2.me/submissions/720a9100-c42d-49a3-a0e6-d6bf5c78b19d

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} :
    row (linearCode n3 n5 n6) ⟨0, by decide⟩ = fun _ : Fin (n3 + n5 + n6) => false := by
  funext t
  by_cases h1 : t.val < n3
  · simp [row, colBit, linearCode, h1, col3]
  · by_cases h2 : t.val < n3 + n5
    · simp [row, colBit, linearCode, h1, h2, col5]
    · simp [row, colBit, linearCode, h1, h2, col6]
end N4Code
