-- Prove2me | solution 1 for N4Code.F2_linear
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:07:37.166293+00:00
-- url     : https://prove2.me/submissions/70601a85-c61e-454b-8f7a-f00073968853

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
theorem _root_.solution : IsLinear F2 := by
  constructor
  · intro t
    fin_cases t <;> decide
  · exact Or.inl ⟨by decide, by decide⟩
end N4Code
