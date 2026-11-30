-- Prove2me | solution 1 for N4Code.strictBetter3_of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:59:44.539918+00:00
-- url     : https://prove2.me/submissions/aba4387c-949d-4232-a15c-6e620589a981

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_c4.hex_b8.Thm_N4Code_universalEqual_of_equivalent
import Theorems.hex_4d.hex_2b.Thm_N4Code_universalStrictBetter_of_eq_left


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {C Ct : Code 3} (hEq : Equivalent C Ct) (hS : StrictBetter3 Ct) :
    StrictBetter3 C := by
  rcases hS with ⟨D, hD⟩
  exact ⟨D, universalStrictBetter_of_eq_left hD
    (universalEqual_of_equivalent C Ct hEq)⟩
end N4Code
