-- Prove2me | solution 1 for N4Code.classify3_of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:00:21.318442+00:00
-- url     : https://prove2.me/submissions/ddec2bf8-0448-4813-ae4d-e5956b335d45

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_0c.hex_01.Thm_N4Code_inSet3_of_equiv
import Theorems.hex_44.hex_fb.Thm_N4Code_strictBetter3_of_equiv

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {C Ct : Code 3} (hEq : Equivalent C Ct)
    (h : InSet3 Ct ∨ StrictBetter3 Ct) :
    InSet3 C ∨ StrictBetter3 C := by
  rcases h with hIn | hStrict
  · exact Or.inl (inSet3_of_equiv hEq hIn)
  · exact Or.inr (strictBetter3_of_equiv hEq hStrict)
end N4Code
