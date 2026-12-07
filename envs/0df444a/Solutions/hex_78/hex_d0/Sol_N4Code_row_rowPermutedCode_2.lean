-- Prove2me | solution 2 for N4Code.row_rowPermutedCode
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:04:09.150971+00:00
-- url     : https://prove2.me/submissions/6b8adcdd-526c-47b2-aaf9-2dd7b64a0749

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
theorem solution {n : ℕ} (ρ : Equiv (Fin 4) (Fin 4)) (C : Code n) (j : Fin 4) :
    row (rowPermutedCode ρ C) j = row C (ρ j) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
