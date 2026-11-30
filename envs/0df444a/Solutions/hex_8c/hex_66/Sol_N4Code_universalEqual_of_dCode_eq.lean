-- Prove2me | solution 1 for N4Code.universalEqual_of_dCode_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:18.103832+00:00
-- url     : https://prove2.me/submissions/c8b26ee1-878e-4adc-ba10-2241b8c99ac3

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} {C D : Code n}
    (h : ∀ y : Word n, dCode C y = dCode D y) :
    UniversalEqual C D := by
  intro ε hε0 hε1
  unfold lambda
  congr 1
  apply Finset.sum_congr rfl
  intro y hy
  rw [h y]
end N4Code
