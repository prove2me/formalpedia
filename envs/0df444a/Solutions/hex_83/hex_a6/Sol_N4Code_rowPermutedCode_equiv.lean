-- Prove2me | solution 1 for N4Code.rowPermutedCode_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:57:26.859438+00:00
-- url     : https://prove2.me/submissions/8435c357-ec32-46bf-8b1e-b16310c78d95

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (ρ : Equiv (Fin 4) (Fin 4)) (C : Code n) :
    Equivalent C (rowPermutedCode ρ C) := by
  refine ⟨ρ, Equiv.refl (Fin n), fun _ => false, ?_⟩
  intro t
  simp [rowPermutedCode]
end N4Code
