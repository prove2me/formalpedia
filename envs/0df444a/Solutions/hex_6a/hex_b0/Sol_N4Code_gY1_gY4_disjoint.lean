-- Prove2me | solution 1 for N4Code.gY1_gY4_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:34:16.3465+00:00
-- url     : https://prove2.me/submissions/1ec597b1-6c95-40f0-bfc4-f6e34df96851

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (dO dP : Word n → ℕ) (t : Fin n) (y : Word n) :
    ¬ (gY1 dO dP t y ∧ gY4 dO dP t y) := by
  rintro ⟨hy1, hy4⟩
  rcases hy4 with ⟨h4a, h4b, h4c⟩
  rcases hy1 with hy1 | hy1
  · rcases hy1 with ⟨h1a, h1b⟩
    omega
  · rcases hy1 with ⟨h1a, h1b, h1c⟩
    omega
end N4Code
