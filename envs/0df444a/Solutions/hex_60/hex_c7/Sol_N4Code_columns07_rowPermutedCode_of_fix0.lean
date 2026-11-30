-- Prove2me | solution 1 for N4Code.columns07_rowPermutedCode_of_fix0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:29:43.294589+00:00
-- url     : https://prove2.me/submissions/f56e4d52-d8aa-47ad-a9ef-d7e80d0649b9

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (ρ : Equiv (Fin 4) (Fin 4)) (C : Code n)
    (h07 : Columns07 C) (hρ0 : ρ 0 = 0) : Columns07 (rowPermutedCode ρ C) := by
  intro t
  change (rowPermute ρ (C t)) 0 = false
  rw [show rowPermute ρ (C t) 0 = C t (ρ 0) by rfl, hρ0]
  exact h07 t
end N4Code
