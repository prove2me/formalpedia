-- Prove2me | solution 1 for N4Code.row_rowPermutedCode
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:04:10.757723+00:00
-- url     : https://prove2.me/submissions/10b4d867-aae3-4d78-b38f-05ac86a00d5c

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (ρ : Equiv (Fin 4) (Fin 4)) (C : Code n) (j : Fin 4) :
    row (rowPermutedCode ρ C) j = row C (ρ j) := by
  funext t
  simp [row, rowPermutedCode, rowPermute, colBit]
end N4Code
