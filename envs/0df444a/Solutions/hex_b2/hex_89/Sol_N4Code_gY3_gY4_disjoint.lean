-- Prove2me | solution 1 for N4Code.gY3_gY4_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:34:33.303144+00:00
-- url     : https://prove2.me/submissions/793691c0-4571-4bc6-86d5-1e30de54f1dc

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (dO dP : Word n → ℕ) (t : Fin n) (y : Word n) :
    ¬ (gY3 dO dP t y ∧ gY4 dO dP t y) := by
  rintro ⟨hy3, hy4⟩
  rcases hy4 with ⟨h4a, h4b, h4c⟩
  rcases hy3 with ⟨h3a, h3b, h3c⟩
  omega
end N4Code
