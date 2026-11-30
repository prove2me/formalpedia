-- Prove2me | solution 1 for N4Code.gY1_gY2_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:33:58.936502+00:00
-- url     : https://prove2.me/submissions/b7257fc8-d034-41e0-ae83-aa93d8efa1b9

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (dO dP : Word n → ℕ) (t : Fin n) (y : Word n) :
    ¬ (gY1 dO dP t y ∧ gY2 dO dP t y) := by
  rintro ⟨hy1, hy2⟩
  rcases hy2 with hy2 | hy2
  · rcases hy2 with ⟨h2a, h2b⟩
    rcases hy1 with hy1 | hy1
    · rcases hy1 with ⟨h1a, h1b⟩
      omega
    · rcases hy1 with ⟨h1a, h1b, h1c⟩
      omega
  · rcases hy2 with ⟨h2a, h2b, h2c⟩
    rcases hy1 with hy1 | hy1
    · rcases hy1 with ⟨h1a, h1b⟩
      omega
    · rcases hy1 with ⟨h1a, h1b, h1c⟩
      omega
end N4Code
